import Pipeline.Surface.Tr.Whole.Records.BodyExpr
import Pipeline.Surface.Tr.Whole.Records.BodySingleSlots
import Pipeline.Surface.Tr.Whole.Records.BodyIntrinsicSlot
import Pipeline.Surface.Tr.Whole.Records.BodyCollectionSlots
import Pipeline.Surface.Tr.Whole.Records.BodyArmSlots
import Pipeline.Surface.Tr.Whole.Records.BodyReplayIf

/-! F0019, #440. Lift expression visits through either checker exit
while retaining one enclosing statement for all descendants. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyLimits.Occurrence
variable {st b a : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d : Nat} {e x : SExpr} {u : St} {w : Option Check.Ty} {sp : Span} {v : V}

/-- Projections and unary operators check their operand in full even
when the enclosing expression stops just after its inner write. -/
theorem During.single {kind} (full : Bool) (form : BodyLayout.Operand.Single kind e)
    (scan : ∀ i, kind ≠ .unary .neg (.mk (.int i) e.sp))
    (p : Nested d b e none x u) :
    During b (.mk kind sp)
      (if full then Check.exprAt (d+3) (.mk kind sp) w
       else Check.exprInnerAt (d+2) (.mk kind sp) w) x u := by
  apply encloseEither full (sites := fun n => BodyLimits.Occurrence.visit n (.expr e))
    (by cases form <;> (rintro (_|i) s a miss <;> cases miss <;> rfl)) (fun _ => by cases form <;> rfl) p.cost
  intro n m y a h active room body
  obtain ⟨_,run⟩ := form.visit scan body
  exact p.keep h active room run

theorem Anchored.site (anchor : Anchored rs c d b e w) :
    VisitSite rs c d b e w := by
  obtain ⟨full,run,i,s,parent,hint,root,lift⟩ := anchor
  cases full with
  | true => exact .inl ⟨run,i,s,parent,hint,root,lift⟩
  | false => exact .inr fun slot => ⟨i,s,parent,hint,root,lift slot⟩

theorem Anchored.single {kind} (parent : Anchored rs c (d+3) b (.mk kind sp) w)
    (form : BodyLayout.Operand.Single kind e)
    (scan : ∀ i, kind ≠ .unary .neg (.mk (.int i) e.sp)) :
    Enclosed rs c d b e none := by
  refine parent.descend ?_ (fun full {_ _} slot => During.single full form scan slot)
  intro v z body
  obtain ⟨_,checked⟩ := form.visit scan body
  exact ⟨_,_,checked⟩

/-- An inner-only operand may itself be a projection or unary operator.
Preserve its actual check and the parent's fixed boundary for the next step. -/
theorem Anchored.inner {j t} (parent : Anchored rs c d b e w)
    (run : (Check.exprInnerAt (j+1) x t).run a = .ok (v,u))
    (keep : ∀ (full : Bool) {f z}, InnerNested (j+1) a x t f z →
      During b e (if full then Check.exprAt d e w else Check.exprInnerAt (d-1) e w) f z) :
    Anchored rs c (j+2) a x t := by
  obtain ⟨full,_,i,s,p,hint,root,lift⟩ := parent
  exact ⟨false,⟨_,_,run⟩,i,s,p,hint,root,fun slot => lift (keep full slot)⟩

theorem Anchored.bitProbe {r}
    (outer : Anchored rs c (d+5) b (.mk (.binary .in_ x r) sp) w)
    (literal : Check.literalSet r = true)
    (inner : (Check.exprInnerAt (d+1) x (some .int)).run b = .ok (v,a))
    (bits : Check.isBv v.ty = true) :
    Anchored rs c (d+2) b x (some .int) :=
  outer.inner inner fun full {_ _} slot => During.bitProbe full literal inner bits slot

theorem Anchored.sibling {op l start y}
    (outer : Anchored rs c (d+8) start (.mk (.binary op l x) sp) w)
    (kind : UsesPair op l w) (order : LeftFirst start l x)
    (lhs : (Check.exprAt (d+2) l none).run start = .ok (y,b))
    (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy y.ty))).run b = .ok (v,a)) :
    Anchored rs c (d+2) b x (some (Check.siblingTy y.ty)) :=
  outer.inner inner fun full {_ _} slot => During.sibling full kind order lhs inner slot

theorem Anchored.typedSibling {i op l start y}
    (outer : Anchored rs c (i+5) start (.mk (.binary op l x) sp) w)
    (kind : TypedOp op) (prev : TypedOp.Sibling op w start l x i (d+2) y b)
    (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy y.ty))).run b = .ok (v,a)) :
    Anchored rs c (d+2) b x (some (Check.siblingTy y.ty)) :=
  outer.inner inner fun full {_ _} slot => During.typedSibling full kind prev inner slot

variable {n : Nat}

/-- A first missing visit has no gap at any strictly larger checker
depth. Quantify over scopes because binders can change the context. -/
structure VisitGap (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (b : St) (e : SExpr) (w : Option Check.Ty) : Prop where
  nested : d + 3 < checkDepth
  missing : ¬ Anchored rs c d b e w
  parents : ∀ {cx j s p t m}, d < j → ValuePath rs cx j s p t m → Anchored rs cx j s p t

/-- Induct towards the statement depth. The induction hypothesis
only concerns real value checks, never a skipped prefix. -/
theorem VisitPath.anchorOfGaps
    (other : ∀ {cx i s p t m}, ValuePath rs cx (i+2) s p t m →
      VisitGap rs cx (i+2) s p t → False)
    (visit : ValuePath rs c (d+2) b e w n) : Anchored rs c (d+2) b e w := by
  have covered (k : Nat) : ∀ {cx j s p t m}, 2 ≤ j → checkDepth ≤ j+k →
      ValuePath rs cx j s p t m → Anchored rs cx j s p t := by
    induction k with
    | zero =>
      intro cx j s p t m _ bound path
      exact False.elim (Nat.not_le_of_lt path.location.1 (by simpa using bound))
    | succ k ih =>
      intro cx j s p t m enough bound path
      obtain ⟨i,rfl⟩ : ∃ i, j = i + 2 := ⟨j-2,by omega⟩
      rcases path.location.2 rfl with ⟨root,_⟩ | nested
      · exact root.enclosed.anchored
      apply Classical.byContradiction
      intro missing
      apply other path
      refine ⟨nested,missing,?_⟩
      intro child d start x hint fuel less visit
      exact ih (by omega) (by omega) visit
  exact covered checkDepth (by omega) (by omega) visit

theorem VisitSites.ofGaps
    (other : ∀ {cx i s p t m}, ValuePath rs cx (i+2) s p t m →
      VisitGap rs cx (i+2) s p t → False) :
    VisitSites rs c := by
  intro i s p t m path
  exact (path.anchorOfGaps other).site

theorem VisitGap.single {kind t} (gap : VisitGap rs c d b e none)
    (parent : ValuePath rs c (d+3) b (.mk kind sp) t n)
    (form : BodyLayout.Operand.Single kind e)
    (scan : ∀ i, kind ≠ .unary .neg (.mk (.int i) e.sp)) : False :=
  gap.missing ((gap.parents (by omega) parent).single form scan).anchored

theorem VisitGap.component {i pos} (gap : VisitGap rs c d b e none)
    (parent : ValuePath rs c (d+3) b (.mk (.component e i pos) sp) w n) : False :=
  gap.single parent .component (by intro i eq; cases eq)

theorem VisitGap.negated (gap : VisitGap rs c d b e none)
    (parent : ValuePath rs c (d+3) b (.mk (.unary .not e) sp) w n) : False :=
  gap.single parent .unary (by intro i eq; cases eq)

theorem VisitGap.minus (gap : VisitGap rs c d b e none)
    (parent : ValuePath rs c (d+3) b (.mk (.unary .neg e) sp) w n)
    (nonliteral : ∀ k, e.k ≠ .int k) : False := by
  apply gap.single parent .unary
  intro i eq
  exact nonliteral i (congrArg _root_.Surface.Expr.k (ExprKind.unary.inj eq).2)

/-- Translation can visit the two endpoints without a value path
for the range itself. Recover that intermediate check from the
membership order, including its input state. -/
theorem Anchored.memberBound {l lo hi incl p j start t mid hint}
    (parent : Anchored rs c (d+3+4) b (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp) w)
    (order : MemberOrder (d+3) b l (.mk (.range lo hi incl) p) j start t mid hint)
    (pos : (x = lo ∧ a = mid) ∨
      (x = hi ∧ ∃ y, (Check.exprAt d lo (some .int)).run mid = .ok (y,a))) :
    Enclosed rs c d a x (some .int) := by
  obtain ⟨same,run⟩ := order.rangeInput
  subst mid
  have container : Enclosed rs c (d+3) b (.mk (.range lo hi incl) p) none :=
    parent.descend (fun _ => run)
      (fun full {_ _} slot => During.rangeContainer full slot)
  exact container.endpoint pos

/-- Sufficient evidence for a child check below a value
visit. Each alternative uses the actual checker input. -/
inductive DirectParent (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat) :
    St → SExpr → Option Check.Ty → Prop where
  | single {kind sp b x w n}
      (parent : ValuePath rs c (d+3) b (.mk kind sp) w n)
      (form : BodyLayout.Operand.Single kind x)
      (scan : ∀ j, kind ≠ .unary .neg (.mk (.int j) x.sp)) :
      DirectParent rs c d b x none
  | arm {outer x arms sp b w n y m target p e a u hint t σ k}
      (parent : ValuePath rs outer (d+3) b (.mk (.match_ x arms) sp) w n)
      (first : (Check.exprAt d x none).run b = .ok (y,m))
      (row : RowAt d arms y.ty target m w p e a u hint)
      (scope : ArmContext outer t σ arms p e k c) :
      DirectParent rs c d u e hint
  | scrutinee {arms sp b x w n}
      (parent : ValuePath rs c (d+3) b (.mk (.match_ x arms) sp) w n) :
      DirectParent rs c d b x none
  | field {f sp b x w n} (parent : ValuePath rs c (d+3) b (.mk (.field x f) sp) w n) :
      DirectParent rs c d b x none
  | indexed {r sp b x w n} (parent : ValuePath rs c (d+3) b (.mk (.index x r) sp) w n) :
      DirectParent rs c d b x none
  | indexKey {l sp w n b x v a k ty}
      (parent : ValuePath rs c (d+3) b (.mk (.index l x) sp) w n)
      (base : (Check.exprAt d l none).run b = .ok (v,a)) (dom : Domain ty v.ty k) :
      DirectParent rs c d a x (some k)
  | endpoint {l r incl sp w n b a x}
      (parent : ValuePath rs c (d+3) b (.mk (.range l r incl) sp) w n)
      (pos : (x = l ∧ a = b) ∨ (x = r ∧ ∃ y, (Check.exprAt d l (some .int)).run b = .ok (y,a))) :
      DirectParent rs c d a x (some .int)
  | logicLeft {actual op l r sp w n b a}
      (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
      (kind : Logical op) (left : Spine op d d b l a) :
      DirectParent rs c d b l (some .bool)
  | arithLeft {actual op l r sp w n b a t v}
      (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
      (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
      (left : ArithSpine op d t d b l v a) : DirectParent rs c d b l none
  | logicRight {actual op l r sp w n b j a}
      (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
      (kind : Logical op) (ordinary : op = .implies → j = d)
      (left : Spine op d j b l a) : DirectParent rs c d a r (some .bool)
  | arithRight {actual op l r sp w n b j a t v}
      (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
      (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
      (left : ArithSpine op d t j b l v a) : DirectParent rs c d a r (some t)
  | paired {outer b op l r sp w n left a e t}
      (parent : ValuePath rs outer (d+6) b (.mk (.binary op l r) sp) w n)
      (kind : UsesPair op l w) (pos : PairPosition d b l r left a e t)
      (same : BodyStmt.caller c = BodyStmt.caller outer) :
      DirectParent rs c d a e t
  | item {xs sp w n b i a x t j}
      (parent : ValuePath rs c (d+3) b (.mk (.tuple xs) sp) w n)
      (pos : Element d b xs (tupleWants xs w) i a x t j) :
      DirectParent rs c d a x t
  | memberBound {l lo hi incl p sp w n b j start t mid hint a x}
      (parent : ValuePath rs c (d+3+4) b (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp) w n)
      (order : MemberOrder (d+3) b l (.mk (.range lo hi incl) p) j start t mid hint)
      (pos : (x = lo ∧ a = mid) ∨ (x = hi ∧ ∃ y, (Check.exprAt d lo (some .int)).run mid = .ok (y,a))) :
      DirectParent rs c d a x (some .int)
  | probe {i b l r sp w n a t u hint}
      (parent : ValuePath rs c (i+4) b (.mk (.binary .in_ l r) sp) w n)
      (order : MemberOrder i b l r d a t u hint) :
      DirectParent rs c d a l t
  | container {b l r sp w n j a t u hint}
      (parent : ValuePath rs c (d+4) b (.mk (.binary .in_ l r) sp) w n)
      (order : MemberOrder d b l r j a t u hint) :
      DirectParent rs c d u r hint
  | mapElement {outer ps b sp w n j a e t}
      (parent : ValuePath rs outer (d+3) b (.mk (.map ps) sp) w n)
      (pos : RowPosition d b ps (mapWants w).1 (mapWants w).2 j a e t)
      (same : BodyStmt.caller c = BodyStmt.caller outer) :
      DirectParent rs c d a e t
  | ifThen {outer b ss tail p sp w start n a e t k test other u hint y}
      (parent : ValuePath rs outer (d+5) start
        (.mk (.if_ test (.mk ss tail p) (some other)) sp) w (n+1))
      (first : IfFirst (d+1) start w test (.mk ss tail p) other u hint y)
      (enter : Check.enter.run u = .ok ((),b))
      (pos : NameVisit d tail hint outer b ss (n-1) c a e t k) :
      DirectParent rs c d a e t
  | blockChild {outer b ss tail p sp w start n a e t k}
      (parent : ValuePath rs outer (d+4) start (.mk (.block (.mk ss tail p)) sp) w (n+1))
      (enter : Check.enter.run start = .ok ((),b))
      (pos : NameVisit d tail w outer b ss n c a e t k) :
      DirectParent rs c d a e t
  | terminalElse {e yes other sp w n b u hint y a t result}
      (parent : ValuePath rs c (d+4) b (.mk (.if_ e yes (some other)) sp) w n)
      (first : IfFirst d b w e yes other u hint y) (stop : FinalElse other)
      (pos : ElsePosition d b w yes other u hint y a t result) :
      DirectParent rs c d a (ifElse other) t
  | ifGuard {e yes other sp w n b a hint v u}
      (parent : ValuePath rs c (d+4) b (.mk (.if_ e yes (some other)) sp) w n)
      (start : IfPrefix d b w e yes other a hint)
      (guard : (Check.exprAt d e (some .bool)).run a = .ok (v,u)) :
      DirectParent rs c d a e (some .bool)
  | seqFilter {outer b x e sp w n a}
      (parent : ValuePath rs outer (d+3) b (.mk (.seqOf x [] (some e)) sp) w n)
      (enter : Check.enter.run b = .ok ((),a)) (scope : c = outer.deeper) :
      DirectParent rs c d a e (some .bool)
  | seqValue {outer b e filter sp w n a u}
      (parent : ValuePath rs outer (d+3) b (.mk (.seqOf e [] filter) sp) w n)
      (enter : Check.enter.run b = .ok ((),a)) (guard : FilterRun d a filter u)
      (scope : c = outer.deeper) :
      DirectParent rs c d u e (seqWant w)
  | seqElement {xs b sp w n j a t v z}
      (parent : ValuePath rs c (d+4) b (.mk (.seq xs) sp) w n)
      (pos : ListPosition d xs b (seqWant w) j a t)
      (checked : (Check.exprAt d xs[j]! t).run a = .ok (v,z)) :
      DirectParent rs c d a xs[j]! t
  | setElement {xs b sp w n j a t v z}
      (parent : ValuePath rs c (d+4) b (.mk (.set xs) sp) w n)
      (pos : ListPosition d xs b (setWant w) j a t)
      (checked : (Check.exprAt d xs[j]! t).run a = .ok (v,z)) :
      DirectParent rs c d a xs[j]! t
  | memberElement {l xs p b sp w n i s q u hint j a t v z}
      (parent : ValuePath rs c (d+4+4) b (.mk (.binary .in_ l (.mk (.set xs) p)) sp) w n)
      (order : MemberOrder (d+4) b l (.mk (.set xs) p) i s q u hint)
      (pos : ListPosition d xs u (setWant hint) j a t)
      (checked : (Check.exprAt d xs[j]! t).run a = .ok (v,z)) :
      DirectParent rs c d a xs[j]! t

section Membership
open BodyHistory
variable {l r : SExpr} {j : Nat} {t hint : Option Check.Ty}

/-- The order in a value path names both inputs. Recover the exact end
of the second operand as well, for either exit of the parent. -/
def MemberEnd (d : Nat) (b : St) (l r : SExpr) (z : St) : Prop :=
  ∀ {sp w v out}, (Check.exprBodyAt (d+2) (.mk (.binary .in_ l r) sp) w).run b =
    .ok (v,out) → out = z

theorem MemberOrder.stages (order : MemberOrder d b l r j a t u hint) :
    ∃ y z, (Check.exprAt d r hint).run u = .ok (y,z) ∧
      ((a = b ∧ MemberEnd d b l r z ∧
        ((∃ p, (Check.exprAt j l t).run b = .ok (p,u)) ∨
         (j = d+1 ∧ t = some .int ∧ Check.literalSet r = true ∧
           ∃ p, (Check.exprInnerAt d l (some .int)).run b = .ok (p,u) ∧ Check.isBv p.ty = true))) ∨
       (u = b ∧ a = z ∧ ∃ p last, (Check.exprAt j l t).run z = .ok (p,last) ∧
         MemberEnd d b l r last)) := by
  cases order with
  | bits literal inner width rhs =>
    refine ⟨_,_,rhs,.inl ⟨rfl,?_,.inr ⟨rfl,rfl,literal,_,inner,width⟩⟩⟩
    intro sp w v out body
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    rw [Check.binaryAt.eq_def] at body
    simp only [literal,↓reduceIte,Check.probeTy,StateT.run_bind,inner,okBind,width,pure_bind,rhs] at body
    cases body; rfl
  | ints literal lhs rhs =>
    refine ⟨_,_,rhs,.inl ⟨rfl,?_,.inl ⟨_,lhs⟩⟩⟩
    rw [Check.exprAt] at lhs
    obtain ⟨raw,_,inner,meet⟩ := bindRun lhs
    have width : Check.isBv raw.ty = false := by
      have compat := (expectedResult meet).1 _ rfl
      generalize raw.ty = ty at *
      cases ty <;> first | rfl | contradiction
    intro sp w v out body
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    rw [Check.binaryAt.eq_def] at body
    simp only [literal,↓reduceIte,Check.probeTy,StateT.run_bind,inner,okBind,width,
      Bool.false_eq_true,meet,pure_bind,rhs] at body
    cases body; rfl
  | context other ctx lhs rhs =>
    refine ⟨_,_,rhs,.inl ⟨rfl,?_,.inl ⟨_,lhs⟩⟩⟩
    intro sp w v out body
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    rw [Check.binaryAt.eq_def] at body
    dsimp only at body
    rw [ite_eq_right other] at body
    rw [StateT.run_bind,ctx,okBind] at body
    simp only [↓reduceIte,StateT.run_bind,okBind,lhs,rhs] at body
    cases body; rfl
  | container other ctx rhs elem lhs =>
    refine ⟨_,_,rhs,.inr ⟨rfl,rfl,_,_,lhs,?_⟩⟩
    intro sp w v out body
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    rw [Check.binaryAt.eq_def] at body
    dsimp only at body
    rw [ite_eq_right other] at body
    rw [StateT.run_bind,ctx,okBind] at body
    simp only [↓reduceIte,StateT.run_bind,okBind,Bool.false_eq_true,rhs,elem,lhs] at body
    cases body; rfl

open BodyHistory.Slots BodyLayout.Operand
local notation "walk" => BodyLimits.Occurrence.visit

/-- A full probe runs first for a contextual domain and last when the
domain supplies its type. The bit-vector probe uses the inner rule. -/
theorem During.memberProbe {y z post} (full : Bool)
    (rhs : (Check.exprAt d r hint).run u = .ok (y,z))
    (steps : (a = b ∧ MemberEnd d b l r z ∧
        ∃ p, (Check.exprAt j l t).run b = .ok (p,u)) ∨
      (u = b ∧ a = z ∧ ∃ p last, (Check.exprAt j l t).run z = .ok (p,last) ∧
        MemberEnd d b l r last))
    (slot : Nested j a l t x post) :
    During b (.mk (.binary .in_ l r) sp)
      (if full then Check.exprAt (d+4) (.mk (.binary .in_ l r) sp) w
       else Check.exprInnerAt (d+3) (.mk (.binary .in_ l r) sp) w) x post := by
  have pair : Pair l r (.mk (.binary .in_ l r) sp) := .binary
  apply encloseEither full (sites := fun n => walk n (.expr l) >>= fun _ => walk n (.expr r))
    (by rintro (_|i) s z miss <;> cases miss <;> rfl) (fun _ => pair.walks)
    (fun n => Cost.seq (slot.cost n) growsVisit)
  intro n m v out h active room body
  obtain ⟨left,right⟩ := room.split (slot.cost n) growsVisit
  have apart : ∀ {q : Focus}, q.key.span = x.sp → Good q r :=
    fun eq => child.expr (d := n) fun _ => by rw [eq]; exact right.none growsVisit
  rcases steps with ⟨rfl,finish,_,lhs⟩ | ⟨rfl,rfl,_,_,lhs,finish⟩
  · rw [finish body]
    obtain ⟨saved,snap⟩ := slot.keep h active left lhs
    exact ⟨((Slots.step d).exprAt _ _ (apart rfl) saved rhs).1,snap⟩
  · rw [finish body]
    have pre := ((Slots.step d).exprAt _ _ (apart rfl) h rhs).1
    exact slot.keep pre ((((Pass.step d).exprAt _ _).run (b := true) rhs).record.trans active) left lhs

theorem Anchored.memberProbe
    (parent : Anchored rs c (d+4) b (.mk (.binary .in_ l r) sp) w)
    (order : MemberOrder d b l r j a t u hint) :
    Anchored rs c j a l t := by
  obtain ⟨_,_,rhs,steps⟩ := order.stages
  rcases steps with ⟨rfl,finish,⟨_,lhs⟩ | ⟨rfl,rfl,literal,_,inner,bits⟩⟩ |
    ⟨rfl,rfl,_,_,lhs,finish⟩
  · exact (parent.descend (fun _ => ⟨_,_,lhs⟩) fun full {_ _} slot =>
      During.memberProbe full rhs (.inl ⟨rfl,finish,_,lhs⟩) slot).anchored
  · cases d with
    | zero => rw [Check.exprInnerAt] at inner; contradiction
    | succ d => exact parent.bitProbe literal inner bits
  · exact (parent.descend (fun _ => ⟨_,_,lhs⟩) fun full {_ _} slot =>
      During.memberProbe full rhs (.inr ⟨rfl,rfl,_,_,lhs,finish⟩) slot).anchored

/-- The domain always receives a full check, even when the preceding
probe stops at the inner write or translation selects set entries. -/
theorem During.memberContainer {post} (full : Bool)
    (order : MemberOrder d b l r j a t u hint)
    (slot : Nested d u r hint x post) :
    During b (.mk (.binary .in_ l r) sp)
      (if full then Check.exprAt (d+4) (.mk (.binary .in_ l r) sp) w
       else Check.exprInnerAt (d+3) (.mk (.binary .in_ l r) sp) w) x post := by
  have pair : Pair l r (.mk (.binary .in_ l r) sp) := .binary
  apply encloseEither full (sites := fun n => walk n (.expr l) >>= fun _ => walk n (.expr r))
    (by rintro (_|i) s z miss <;> cases miss <;> rfl) (fun _ => pair.walks)
    (fun n => Cost.seq growsVisit (slot.cost n))
  intro n m v out h active room body
  obtain ⟨left,right⟩ := room.split growsVisit (slot.cost n)
  have apart : ∀ {q : Focus}, q.key.span = x.sp → Good q l :=
    fun eq => child.expr (d := n) fun _ => by rw [eq]; exact left.none growsVisit
  obtain ⟨_,_,rhs,steps⟩ := order.stages
  rcases steps with ⟨_,finish,first⟩ | ⟨rfl,_,_,_,lhs,finish⟩
  · rw [finish body]
    rcases first with ⟨_,lhs⟩ | ⟨_,_,_,_,inner,_⟩
    · have pre := ((Slots.step j).exprAt _ _ (apart rfl) h lhs).1
      exact slot.keep pre ((((Pass.step j).exprAt _ _).run (b := true) lhs).record.trans active) right rhs
    · have frame := intrinsicInterval inner (Index.Good.some (Index.Nominal.scalar (by trivial)))
      exact slot.keep (frame.safe (apart rfl) h) (frame.progress.record.trans active) right rhs
  · rw [finish body]
    obtain ⟨saved,snap⟩ := slot.keep h active right rhs
    exact ⟨((Slots.step j).exprAt _ _ (apart rfl) saved lhs).1,snap⟩

theorem Anchored.memberContainer
    (parent : Anchored rs c (d+4) b (.mk (.binary .in_ l r) sp) w)
    (order : MemberOrder d b l r j a t u hint) :
    Enclosed rs c d u r hint := by
  obtain ⟨_,_,rhs,_⟩ := order.stages
  exact parent.descend (fun _ => ⟨_,_,rhs⟩) fun full {_ _} slot =>
    During.memberContainer full order slot

end Membership

section Lists
open BodyHistory BodyHistory.Slots BodyLayout.Operand
variable {xs : List SExpr} {pre : Option (Nat × V)} {is : List Nat} {i j : Nat}
  {ty : Check.Ty} {z : St} {t : Option Check.Ty}

theorem StepPosition.freshAt (pos : StepPosition d xs pre b is w j a t) :
    j ∈ is ∧ Fresh pre j := by
  induction pos with
  | here fresh => exact ⟨List.mem_cons_self,fresh⟩
  | next _ _ _ ih | skip _ _ ih => exact ⟨List.mem_cons_of_mem _ ih.1,ih.2⟩

theorem ListPosition.index (pos : ListPosition d xs b w j a t) : j ∈ List.range xs.length := by
  cases pos with
  | direct _ atPos | later _ _ atPos => exact atPos.freshAt.1
  | first pick => exact (seedIndexRun pick).2 _ rfl

/-- Isolate a source index before moving a seed out of order. Equal
element syntax at another index stays in the disjointness check. -/
theorem ListPosition.isolate {n post} (pos : ListPosition d xs b w j a t)
    (slot : Nested d a xs[j]! t x post) :
    let sites := fun e : SExpr => BodyLimits.Occurrence.visit n (.expr e)
    Cost x.sp (xs.forM sites) 1 ∧
      (Room x.sp (xs.forM sites) 1 → Room x.sp (sites xs[j]!) 1 ∧
        ∀ i ∈ List.range xs.length, i ≠ j → Slots.Apart x.sp (sites xs[i]!)) := by
  have hit := pos.index
  have perm : (List.range xs.length).Perm (j :: (List.range xs.length).filter (· != j)) := by
    apply (List.perm_ext_iff_of_nodup List.nodup_range
      (List.nodup_cons.mpr ⟨by simp,List.nodup_range.filter _⟩)).mpr
    intro k
    by_cases eq : k = j <;> simp [eq,hit]
  have elements : ((List.range xs.length).map fun i => xs[i]!) = xs := by
    apply List.ext_getElem (by simp)
    intro i h lt
    simp [List.getElem?_eq_getElem lt]
  have order := perm.map fun i => xs[i]!
  rw [elements,List.map_cons] at order
  obtain ⟨cost,cut⟩ := focusItem (f := fun e : SExpr => BodyLimits.Occurrence.visit n (.expr e))
    order (fun _ => growsVisit) (slot.cost n)
  refine ⟨cost,fun room => ⟨(cut room).1,?_⟩⟩
  intro i mem ne
  exact (cut room).2 _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨mem,by simpa using ne⟩,rfl⟩)

/-- A reused seed has no checker call in this loop. Only fresh indices
need a disjointness proof. -/
theorem Steps.preserve {k : Focus} (steps : Steps d xs pre ty b is w z)
    (good : ∀ i ∈ is, Fresh pre i → Good k xs[i]!) (h : State k b) :
    State k z := by
  induction steps with
  | nil => exact h
  | check fresh run _ _ ih =>
    exact ih (fun _ mem => good _ (List.mem_cons_of_mem _ mem))
      (((Slots.step d).exprAt _ _ (good _ List.mem_cons_self fresh) h run).1)
  | reuse _ _ ih => exact ih (fun _ mem => good _ (List.mem_cons_of_mem _ mem)) h

theorem StepPosition.keep {n m post} (pos : StepPosition d xs pre b is w j a t)
    (steps : Steps d xs pre ty b is w z) (unique : is.Nodup)
    (slot : Nested d a xs[j]! t x post)
    (room : Room x.sp (BodyLimits.Occurrence.visit n (.expr xs[j]!)) 1)
    (apart : ∀ i ∈ is, i ≠ j → Slots.Apart x.sp (BodyLimits.Occurrence.visit n (.expr xs[i]!)))
    (h : State (focus m x.sp) b) (active : b.record = true) :
    State (save (focus m x.sp) post) z ∧ Snapshot (focus m x.sp) post := by
  induction pos with
  | here fresh =>
    cases steps with
    | reuse hit => exact (fresh _ _ hit rfl).elim
    | check _ run _ rest =>
      obtain ⟨saved,snap⟩ := slot.keep h active room run
      refine ⟨rest.preserve ?_ saved,snap⟩
      intro i mem _
      exact child.expr (d := n) fun _ => apart i (List.mem_cons_of_mem _ mem)
        (fun eq => (List.nodup_cons.mp unique).1 (eq ▸ mem))
  | next fresh run pos ih =>
    cases steps with
    | reuse hit => exact (fresh _ _ hit rfl).elim
    | check _ first _ rest =>
      rw [run] at first
      cases first
      refine ih rest (List.nodup_cons.mp unique).2 slot room
        (fun _ mem => apart _ (List.mem_cons_of_mem _ mem)) ?_
        ((((Pass.step d).exprAt _ _).run (b := true) run).record.trans active)
      refine ((Slots.step d).exprAt _ _ ?_ h run).1
      exact child.expr (d := n) fun _ => apart _ List.mem_cons_self
        (fun eq => (List.nodup_cons.mp unique).1 (eq.symm ▸ pos.freshAt.1))
  | skip hit _ ih =>
    cases steps with
    | check fresh => exact (fresh _ _ hit rfl).elim
    | reuse same rest =>
      rw [hit] at same
      cases same
      exact ih rest (List.nodup_cons.mp unique).2 slot room (fun _ mem => apart _ (List.mem_cons_of_mem _ mem)) h active

/-- A contextual collection has no seed. Without a context, the
deterministic search cannot both fail and select an index. -/
private theorem NoSeed.excludes (order : NoSeed xs none b)
    (pick : (seedIndex xs (List.range xs.length)).run b = .ok (some i,b)) : False := by
  rcases order with bad | empty
  · exact bad rfl
  rw [pick] at empty
  cases empty

theorem ListPosition.keep {n m post} (pos : ListPosition d xs b w j a t)
    (plan : Schedule d xs b ty z w) (slot : Nested d a xs[j]! t x post)
    (room : Room x.sp (xs.forM fun e => BodyLimits.Occurrence.visit n (.expr e)) 1)
    (h : State (focus m x.sp) b) (active : b.record = true) :
    State (save (focus m x.sp) post) z ∧ Snapshot (focus m x.sp) post := by
  obtain ⟨here,apart⟩ := (pos.isolate slot).2 room
  cases pos with
  | direct order loop =>
    cases plan with
    | seed pick => exact (order.excludes pick).elim
    | direct _ steps => exact loop.keep steps List.nodup_range slot here apart h active
  | first pick =>
    cases plan with
    | direct order => exact (order.excludes pick).elim
    | seed other seed _ steps =>
      rw [pick] at other
      cases other
      obtain ⟨saved,snap⟩ := slot.keep h active here seed
      refine ⟨steps.preserve ?_ saved,snap⟩
      intro i mem fresh
      exact child.expr (d := n) fun _ => apart i mem (Ne.symm (fresh _ _ rfl))
  | later pick seed loop =>
    cases plan with
    | direct order => exact (order.excludes pick).elim
    | seed other first _ steps =>
      rw [pick] at other
      cases other
      rw [seed] at first
      cases first
      refine loop.keep steps List.nodup_range slot here apart ?_
        ((((Pass.step d).exprAt _ _).run (b := true) seed).record.trans active)
      refine ((Slots.step d).exprAt _ _ ?_ h seed).1
      exact child.expr (d := n) fun _ => apart _ ((seedIndexRun pick).2 _ rfl)
        (loop.freshAt.2 _ _ rfl)

/-- The parent check determines the inference schedule. The child
visit supplies its own successful run, as in VisitPath.argument. -/
theorem Anchored.elements {kind want}
    (parent : Anchored rs c (d+4) b (.mk kind sp) w)
    (form : Elements kind xs) (pos : ListPosition d xs b want j a t)
    (checked : (Check.exprAt d xs[j]! t).run a = .ok (v,z))
    (schedule : ∀ {y u}, (Check.exprBodyAt (d+2) (.mk kind sp) w).run b = .ok (y,u) →
      ∃ ty, Schedule d xs b ty u want) :
    Enclosed rs c d a xs[j]! t := by
  refine parent.descend (fun _ => ⟨_,_,checked⟩) ?_
  intro full f post slot
  apply encloseEither full
    (sites := fun n => xs.forM fun e => BodyLimits.Occurrence.visit n (.expr e))
    (by cases form <;> (rintro (_|i) s out miss <;> cases miss <;> rfl))
    (fun n => form.walks n) (fun n => (pos.isolate (n := n) slot).1)
  intro n m y u h active room body
  obtain ⟨_,plan⟩ := schedule body
  exact pos.keep plan slot room h active

theorem Anchored.seqElement
    (parent : Anchored rs c (d+4) b (.mk (.seq xs) sp) w)
    (pos : ListPosition d xs b (seqWant w) j a t)
    (checked : (Check.exprAt d xs[j]! t).run a = .ok (v,z)) :
    Enclosed rs c d a xs[j]! t := by
  refine parent.elements .seq pos checked ?_
  intro y u body
  cases xs with
  | nil => have := pos.index; simp at this
  | cons x xs =>
    obtain ⟨_,_,eq,_,plan⟩ := seqRun body
    cases eq
    exact ⟨_,plan⟩

theorem Anchored.setElement
    (parent : Anchored rs c (d+4) b (.mk (.set xs) sp) w)
    (pos : ListPosition d xs b (setWant w) j a t)
    (checked : (Check.exprAt d xs[j]! t).run a = .ok (v,z)) :
    Enclosed rs c d a xs[j]! t := by
  refine parent.elements .set pos checked ?_
  intro y u body
  cases xs with
  | nil => have := pos.index; simp at this
  | cons x xs =>
    obtain ⟨_,_,eq,_,plan⟩ := setRun body
    cases eq
    exact ⟨_,plan⟩

/-- A bit-vector membership translation can jump directly to a set
entry. The checker still runs the complete set literal. -/
theorem Anchored.memberElement {l p i s q hint}
    (parent : Anchored rs c (d+4+4) b (.mk (.binary .in_ l (.mk (.set xs) p)) sp) w)
    (order : MemberOrder (d+4) b l (.mk (.set xs) p) i s q u hint)
    (pos : ListPosition d xs u (setWant hint) j a t)
    (checked : (Check.exprAt d xs[j]! t).run a = .ok (v,z)) :
    Enclosed rs c d a xs[j]! t :=
  (parent.memberContainer order).anchored.setElement pos checked

end Lists

section Maps
open BodyHistory BodyHistory.Slots BodyLayout.Operand
variable {ps : List (SExpr × SExpr)} {j : Nat} {z : St}
  {kw vw t : Option Check.Ty} {kt vt : Check.Ty}

private def rowSites (n : Nat) (ps : List (SExpr × SExpr)) : Collect :=
  (entries ps).forM fun e => BodyLimits.Occurrence.visit n (.expr e)

/-- Row positions count pairs. The occurrence walk counts the key
and value separately, in the same order as the checker. -/
theorem RowPosition.cost (pos : RowPosition d b ps kw vw j a e t)
    (slot : Nested d a e t x u) (n : Nat) : Cost x.sp (rowSites n ps) 1 := by
  induction pos with
  | key => exact Cost.seq (slot.cost n) (growsList fun _ => growsVisit)
  | value => exact Cost.seq growsVisit (Cost.seq (slot.cost n) (growsList fun _ => growsVisit))
  | later _ _ _ ih => exact Cost.seq growsVisit (Cost.seq growsVisit (ih slot))

private theorem afterRows {k : Focus} (rows : Rows d kt vt b ps kw vw z)
    (apart : Slots.Apart k.key.span (rowSites n ps)) (h : State k b) : State k z := by
  induction rows with
  | nil => exact h
  | cons key value _ _ _ ih =>
    obtain ⟨one,more⟩ := apart.seq growsVisit (growsList fun _ => growsVisit)
    obtain ⟨two,tail⟩ := more.seq growsVisit (growsList fun _ => growsVisit)
    have mid := ((Slots.step d).exprAt _ _ (child.expr fun _ => one) h key).1
    exact ih tail ((Slots.step d).exprAt _ _ (child.expr fun _ => two) mid value).1

theorem RowPosition.run (pos : RowPosition d b ps kw vw j a e t)
    (rows : Rows d kt vt b ps kw vw z) :
    ∃ y s, (Check.exprAt d e t).run a = .ok (y,s) := by
  induction pos with
  | key => cases rows with | cons first => exact ⟨_,_,first⟩
  | value key =>
    cases rows with
    | cons first second =>
      rw [key] at first
      cases first
      exact ⟨_,_,second⟩
  | later key value _ ih =>
    cases rows with
    | cons first second _ _ rest =>
      rw [key] at first
      cases first
      rw [value] at second
      cases second
      exact ih rest

private theorem beforeOperand (run : (Check.exprAt d e t).run b = .ok (v,a))
    (apart : Slots.Apart x.sp (BodyLimits.Occurrence.visit n (.expr e)))
    {m} (h : State (focus m x.sp) b) (active : b.record = true) :
    State (focus m x.sp) a ∧ a.record = true :=
  ⟨((Slots.step d).exprAt _ _ (by exact child.expr (d := n) fun _ => apart) h run).1,
    (((Pass.step d).exprAt _ _).run (b := true) run).record.trans active⟩

/-- Preserve a nested write at either half of a row. A key write
must survive its own value check as well as the remaining rows. -/
theorem RowPosition.keep {m} (pos : RowPosition d b ps kw vw j a e t)
    (rows : Rows d kt vt b ps kw vw z) (slot : Nested d a e t x u)
    (room : Room x.sp (rowSites n ps) 1)
    (h : State (focus m x.sp) b) (active : b.record = true) :
    State (save (focus m x.sp) u) z ∧ Snapshot (focus m x.sp) u := by
  induction pos with
  | key =>
    cases rows with
    | cons first second _ _ rest =>
      obtain ⟨one,more⟩ := room.split (slot.cost n) (growsList fun _ => growsVisit)
      obtain ⟨saved,snap⟩ := slot.keep h active one first
      obtain ⟨two,tail⟩ := (more.none (growsList fun _ => growsVisit)).seq
        growsVisit (growsList fun _ => growsVisit)
      refine ⟨afterRows (n := n) rest tail ?_,snap⟩
      exact ((Slots.step d).exprAt _ _ (by exact child.expr (d := n) fun _ => two) saved second).1
  | value key =>
    cases rows with
    | cons first second _ _ rest =>
      rw [key] at first
      cases first
      obtain ⟨one,more⟩ := room.split growsVisit
        (Cost.seq (slot.cost n) (growsList fun _ => growsVisit))
      obtain ⟨two,tail⟩ := more.split (slot.cost n) (growsList fun _ => growsVisit)
      obtain ⟨mid,onKey⟩ := beforeOperand key (one.none growsVisit) h active
      obtain ⟨saved,snap⟩ := slot.keep mid onKey two second
      exact ⟨afterRows (n := n) rest (tail.none (growsList fun _ => growsVisit)) saved,snap⟩
  | later key value pos ih =>
    cases rows with
    | cons first second _ _ rest =>
      rw [key] at first
      cases first
      rw [value] at second
      cases second
      obtain ⟨one,more⟩ := room.split growsVisit (Cost.seq growsVisit (pos.cost slot n))
      obtain ⟨two,tail⟩ := more.split growsVisit (pos.cost slot n)
      obtain ⟨mid,onKey⟩ := beforeOperand key (one.none growsVisit) h active
      obtain ⟨next,onValue⟩ := beforeOperand value (two.none growsVisit) mid onKey
      exact ih rest slot tail next onValue

/-- Both the direct entry and the value under the duplicate-key
guard use the original row check. Neither needs a second run. -/
theorem Anchored.mapElement (parent : Anchored rs c (d+3) b (.mk (.map ps) sp) w)
    (pos : RowPosition d b ps (mapWants w).1 (mapWants w).2 j a e t) :
    Enclosed rs c d a e t := by
  refine parent.descend ?_ ?_
  · intro y s body
    obtain ⟨_,_,_,rows⟩ := mapRun body
    exact pos.run rows
  · intro full f post slot
    apply encloseEither full (sites := fun n => rowSites n ps)
      (by rintro (_|i) s out miss <;> cases miss <;> rfl)
      (fun n => Elements.map.walks n) (pos.cost slot)
    intro n m y u h active room body
    obtain ⟨_,_,_,rows⟩ := mapRun body
    exact pos.keep rows slot room h active

theorem DirectParent.guarded
    (parent : ValuePath rs c (d+3) b (.mk (.map ps) sp) w n)
    (pos : RowPosition d b ps (mapWants w).1 (mapWants w).2 j a e t) :
    DirectParent rs c.deeper d a e t :=
  .mapElement parent pos rfl

end Maps

section Matches
open BodyHistory BodyHistory.Slots
open BodyLayout (ValueRun)
variable {arms : List Arm}
local notation "walk" => BodyLimits.Occurrence.visit

/-- Use the shared recording interval for either exit. The child
selects its own snapshot, which may be below the operand root. -/
theorem During.viaValueRun {kind} (full : Bool)
    (quiet : ∀ {i s a}, (Check.actionCallAt i (.mk kind sp)).run s = .ok (none,a) → a = s)
    (cost : ∀ n, Cost x.sp (walk n (.expr (.mk kind sp))) 1)
    (preserve : ∀ {n m y a}, State (focus m x.sp) b → b.record = true →
      Room x.sp (walk (n+1) (.expr (.mk kind sp))) 1 →
      (Check.exprBodyAt d (.mk kind sp) w).run b = .ok (y,a) →
      State (save (focus m x.sp) u) a ∧ Snapshot (focus m x.sp) u ∧
        (save (focus m x.sp) u).clear sp) :
    During b (.mk kind sp)
      (if full then Check.exprAt (d+2) (.mk kind sp) w
       else Check.exprInnerAt (d+1) (.mk kind sp) w) x u := by
  refine ⟨fun _ h miss => (quiet miss).symm ▸ h,cost,?_⟩
  rintro (_|n) m v z h active room run
  · obtain ⟨_,_,bad,_⟩ := room; contradiction
  have exit : ValueRun d b (.mk kind sp) w z := by
    cases full
    · exact ⟨v,.inr run⟩
    · exact ⟨v,.inl run⟩
  obtain ⟨_,_,body,_⟩ := exit.body
  obtain ⟨held,snap,clear⟩ := preserve h active room body
  exact ⟨exit.finish body held clear,snap⟩

theorem Anchored.scrutinee
    (parent : Anchored rs c (d+3) b (.mk (.match_ e arms) sp) w) :
    Enclosed rs c d b e none := by
  refine parent.descend ?_ ?_
  · intro v z body
    obtain ⟨_,_,first,_⟩ := matchRun body
    exact ⟨_,_,first⟩
  · intro full f post slot
    apply During.viaValueRun full (by rintro (_|i) s a miss <;> cases miss <;> rfl)
      (fun _ => BodyLayout.MatchSlot.costOf slot.cost)
    intro n m v z h active room body
    obtain ⟨_,_,first,_⟩ := matchRun body
    obtain ⟨paid,away,clear⟩ := BodyLayout.MatchSlot.separate
      (k := save (focus m f.sp) post) rfl slot.cost room
    obtain ⟨held,snap⟩ := slot.keep h active paid first
    exact ⟨BodyLayout.MatchSlot.value body first held away,snap,clear⟩

variable {is js : List Nat} {t target : Check.Ty} {z : St} {hint : Option Check.Ty}

/-- The seed search is deterministic for one input state and hint.
Two runs at different inputs need not agree on this order. -/
theorem armOrder.unique (one : armOrder arms b w is) (two : armOrder arms b w js) :
    is = js := by
  rcases one with ⟨rfl,none⟩ | ⟨i,rfl,hit,rfl⟩ <;>
    rcases two with ⟨rfl,other⟩ | ⟨j,eq,pick,rfl⟩
  · rfl
  · rcases none with ne | miss
    · exact (ne eq).elim
    rw [pick] at miss
    cases miss
  · rcases other with ne | miss
    · exact (ne rfl).elim
    rw [hit] at miss
    cases miss
  · rw [hit] at pick
    cases pick
    rfl

theorem Prefix.remaining {rows} (pre : Prefix d arms t b is w a hint)
    (all : ArmSteps d arms t target b (is ++ js) w z rows) :
    ∃ rest, ArmSteps d arms t target a js hint z rest := by
  induction pre generalizing rows with
  | nil => exact ⟨_,all⟩
  | cons enter pat body leave _ ih =>
    cases all with
    | cons entered test checked left _ tail =>
      rw [enter] at entered
      cases entered
      rw [pat] at test
      cases test
      rw [body] at checked
      cases checked
      rw [leave] at left
      cases left
      exact ih tail

/-- Match the actual checker suffix to the translated row, even when
the seed precedes an earlier source index. -/
theorem RowAt.suffix {p out post}
    (row : RowAt d arms t target b w p e a u hint)
    (plan : ArmSchedule d arms t sp b w v z)
    (checked : (Check.exprAt d e hint).run u = .ok (out,post)) :
    ∃ pre i tail start site mid last rows pats,
      armOrder arms b w (pre ++ i :: tail) ∧
      Prefix d arms t b pre w start hint ∧ arms[i]! = .mk p e site ∧
      Check.enter.run start = .ok ((),a) ∧ Check.leave.run post = .ok ((),mid) ∧
      ArmSteps d arms t v.ty mid tail (some (inferred hint out)) last rows ∧
      (Check.exhaustive t pats sp).run last = .ok ((),z) := by
  obtain ⟨pre,i,tail,start,site,order,before,atRow,enter⟩ := row.start
  obtain ⟨_,pat⟩ := row.pattern
  obtain ⟨_,_,_,perm,steps,finish,_⟩ := plan
  rw [perm.unique order] at steps
  obtain ⟨_,rest⟩ := before.remaining steps
  cases rest with
  | cons entered test run leave _ later =>
    rw [enter] at entered
    cases entered
    rw [atRow] at test run
    simp only [armPattern,pat] at test
    cases test
    simp only [armBody,checked] at run
    cases run
    exact ⟨_,_,_,_,_,_,_,_,_,order,before,atRow,enter,leave,later,finish⟩

/-- Both sides of the selected row close their scopes. Forget the
layout results of the suffix to use the same slot proof twice. -/
private theorem ArmSteps.prefix {rows}
    (steps : ArmSteps d arms t target b is w z rows) :
    ∃ last, Prefix d arms t b is w z last := by
  induction steps with
  | nil => exact ⟨_,.nil⟩
  | cons enter pat body leave _ _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.cons enter pat body leave tail⟩

private theorem Prefix.safe {k : Focus} (pre : Prefix d arms t b is w a hint)
    (good : Good k (is.map fun i => arms[i]!)) (h : State k b) : State k a := by
  induction pre with
  | nil => exact h
  | @cons b a u m n i is w p y s hint enter pat body leave _ ih =>
    have start := (Safe.enter h enter).1
    have ready := ((Slots.step d).patternAt _ _ _ start pat).1
    have one : Good k (armBody arms[i]!) := by
      have ok : Good k arms[i]! := good _ List.mem_cons_self
      cases eq : arms[i]! with
      | mk q e site => rw [eq] at ok; exact ok
    have held := ((Slots.step d).exprAt _ _ one ready body).1
    exact ih (fun _ hit => good _ (List.mem_cons_of_mem _ hit)) (Safe.leave held leave).1

private theorem armOrder.rows {pre i tail p site}
    (order : armOrder arms b w (pre ++ i :: tail)) (atRow : arms[i]! = .mk p e site) :
    arms.Perm ((pre.map fun j => arms[j]!) ++ Arm.mk p e site :: (tail.map fun j => arms[j]!)) := by
  have perm := order.perm.symm.map fun j => arms[j]!
  have source : ((List.range arms.length).map fun j => arms[j]!) = arms := by
    apply List.ext_getElem (by simp)
    intro j h lt
    simp [List.getElem?_eq_getElem lt]
  rwa [source,List.map_append,List.map_cons,atRow] at perm

/-- Split the source walk in checker order, then pass the selected
snapshot through scope exit, later arms and exhaustiveness. -/
theorem Anchored.arm {p y m}
    (parent : Anchored rs c (d+3) b (.mk (.match_ x arms) sp) w)
    (first : (Check.exprAt d x none).run b = .ok (y,m))
    (row : RowAt d arms y.ty target m w p e a u hint) :
    Enclosed rs c d u e hint := by
  obtain ⟨out,post,checked,_⟩ := row.body
  refine parent.descend (fun _ => ⟨_,_,checked⟩) ?_
  intro full f last slot
  have cost (n : Nat) : Cost f.sp (walk n (.expr (.mk (.match_ x arms) sp))) 1 := by
    obtain ⟨_,_,_,_,_,order,_,hit,_⟩ := row.start
    exact (BodyLayout.ValueArms.separate (order.rows hit) slot.cost).1
  apply During.viaValueRun full (by rintro (_|i) s a miss <;> cases miss <;> rfl) cost
  intro n mode v z h active room body
  obtain ⟨_,_,scrut,plan⟩ := matchRun body
  rw [first] at scrut
  cases scrut
  obtain ⟨_,_,_,_,_,_,_,_,_,order,pre,hit,enter,leave,after,finish⟩ := row.suffix plan checked
  obtain ⟨_,pat⟩ := row.pattern
  obtain ⟨clear,⟨_,paid⟩,away⟩ :=
    (BodyLayout.ValueArms.separate (order.rows hit) slot.cost).2 room
  obtain ⟨subject,before,_⟩ := away (k := focus mode f.sp) rfl
  obtain ⟨_,_,later⟩ := away (k := save (focus mode f.sp) last) rfl
  have mid := pre.safe before ((Slots.step d).exprAt _ _ subject h first).1
  have ready := ((Slots.step d).patternAt _ _ _ (Safe.enter mid enter).1 pat).1
  have onStart := pre.restore.2.2.2.1.trans
    ((((Pass.step d).exprAt _ _).run (b := true) first).record.trans active)
  have onPat := (((Pass.step d).patternAt _ _ _).run (b := true) pat).record.trans
    ((Pass.Safe.enter.progress (b := true) enter).record.trans onStart)
  obtain ⟨held,snap⟩ := slot.keep ready onPat paid checked
  obtain ⟨_,tail⟩ := after.prefix
  have closed := tail.safe later (Safe.leave held leave).1
  exact ⟨(Safe.exhaustive _ _ _ closed finish).1,snap,fun _ => clear⟩

end Matches

section SequenceLeaf
open BodyHistory BodyHistory.Slots
local notation "walk" => BodyLimits.Occurrence.visit

/-- At a binder-free leaf, the occurrence walk puts the value first.
The checker runs the filter first, so the selected filter write must
survive the value check and the scope exit. -/
theorem Anchored.seqFilter
    (parent : Anchored rs c (d+3) b (.mk (.seqOf x [] (some e)) sp) w)
    (enter : Check.enter.run b = .ok ((),a)) :
    Enclosed rs c.deeper d a e (some .bool) := by
  refine Enclosed.scope (c := c) ?_ rfl
  refine parent.descend ?_ ?_
  · intro y z body
    obtain ⟨_,_,_,_,start,guard,_⟩ := seqLeafRun body
    rw [enter] at start
    cases start
    cases guard with
    | present hit => exact ⟨_,_,hit⟩
  · intro full f post slot
    apply encloseEither full (sites := fun n => walk n (.expr x) >>= fun _ => walk n (.expr e))
      (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => rfl)
      (fun n => Cost.seq growsVisit (slot.cost n))
    intro n m y z h active room body
    obtain ⟨_,_,_,_,start,guard,value,_,leave⟩ := seqLeafRun body
    rw [enter] at start
    cases start
    obtain ⟨away,paid⟩ := room.split growsVisit (slot.cost n)
    cases guard with
    | present hit =>
      have onEntry := (Pass.Safe.enter.progress (b := true) enter).record.trans active
      obtain ⟨saved,snap⟩ := slot.keep (Safe.enter h enter).1 onEntry paid hit
      have kept := ((Slots.step d).exprAt _ _
        (by exact child.expr (d := n) fun _ => away.none growsVisit) saved value).1
      exact ⟨(Safe.leave kept leave).1,snap⟩

private theorem FilterRun.value {filter y z}
    (guard : FilterRun d a filter u) (enter : Check.enter.run b = .ok ((),a))
    (body : (Check.exprBodyAt (d+1) (.mk (.seqOf e [] filter) sp) w).run b = .ok (y,z)) :
    ∃ v m, (Check.exprAt d e (seqWant w)).run u = .ok (v,m) ∧
      Check.leave.run m = .ok ((),z) := by
  obtain ⟨_,_,_,_,start,actual,value,_,leave⟩ := seqLeafRun body
  rw [enter] at start
  cases start
  cases guard with
  | absent => cases actual; exact ⟨_,_,value,leave⟩
  | present run =>
    cases actual with
    | present hit =>
      rw [run] at hit
      cases hit
      exact ⟨_,_,value,leave⟩

theorem Anchored.seqValue {filter}
    (parent : Anchored rs c (d+3) b (.mk (.seqOf e [] filter) sp) w)
    (enter : Check.enter.run b = .ok ((),a)) (guard : FilterRun d a filter u) :
    Enclosed rs c.deeper d u e (seqWant w) := by
  refine Enclosed.scope (c := c) ?_ rfl
  refine parent.descend ?_ ?_
  · intro y z body
    obtain ⟨_,_,value,_⟩ := guard.value enter body
    exact ⟨_,_,value⟩
  · intro full f post slot
    apply encloseEither full (sites := fun n => walk n (.expr e) >>= fun _ =>
        filter.forM fun test => walk n (.expr test))
      (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => rfl)
      (fun n => Cost.seq (slot.cost n) (growsOpt fun _ => growsVisit))
    intro n m y z h active room body
    obtain ⟨_,_,value,leave⟩ := guard.value enter body
    obtain ⟨paid,away⟩ := room.split (slot.cost n) (growsOpt fun _ => growsVisit)
    have onEntry := (Pass.Safe.enter.progress (b := true) enter).record.trans active
    have ready : State (focus m f.sp) u ∧ u.record = true := by
      cases guard with
      | absent => exact ⟨(Safe.enter h enter).1,onEntry⟩
      | present run =>
        exact beforeOperand (n := n) run (away.none growsVisit) (Safe.enter h enter).1 onEntry
    obtain ⟨saved,snap⟩ := slot.keep ready.1 ready.2 paid value
    exact ⟨(Safe.leave saved leave).1,snap⟩

end SequenceLeaf

section Conditionals
open BodyHistory BodyHistory.Slots BodyLayout.Conditions
variable {rows : IfRows} {sites : Array Span} {other last : SExpr} {yes : _root_.Surface.Block}
  {hint : Option Check.Ty} {z : St}

/-- Express the visit's syntax cursor in the shared checker format.
Only the final empty block is stripped. -/
theorem IfChain.shared (chain : IfChain other rows sites last) :
    Chain other rows.toList sites.toList (ifElse last) := by
  induction chain with
  | last stop => exact .last stop
  | more _ ih => simpa using Chain.more ih

/-- Each populated slot ahead of the loop cursor comes from the
initial inference search, in the original checker scope. -/
structure SeedSlots (d : Nat) (b a : St) (rows : IfRows) (last : SExpr)
    (hint : Option Check.Ty) (vs : Array (Option V)) (prior : Option V) (cursor : Nat) : Prop where
  size : vs.size = rows.size
  branch : ∀ i y, cursor ≤ i → i < rows.size → vs[i]! = some y →
    (Check.blockAt d rows[i]!.2 none).run b = .ok (y,a) ∧ hint = some (Check.siblingTy y.ty)
  final : ∀ y, prior = some y →
    (Check.exprAt d (ifElse last) none).run b = .ok (y,a) ∧ hint = some (Check.siblingTy y.ty)

/-- The first then-block remains unchecked at loop entry. With a
single row, a changed hint means the final alternative ran early. -/
theorem IfSeed.prepared (seed : IfSeed d b w rows last a hint)
    (run : (BodyLayout.Conditions.check d rows sites (ifElse last) w).run b = .ok (v,z)) :
    ∃ first vs prior, (complete d rows sites (ifElse last) (hint,first,vs) prior).run a =
      .ok (v,z) ∧ SeedSlots d b a rows last hint vs prior 0 ∧
      (0 < rows.size → vs[0]! = none) ∧
      (rows.size = 1 → (prior = none ↔ hint = w)) := by
  unfold BodyLayout.Conditions.check at run
  obtain ⟨_,_,head,rest⟩ := bindRun run
  change (Check.needsContext (ifTail rows[0]!.2)).run _ = _ at head
  cases seed with
  | direct probe skip =>
    rw [probe] at head
    cases head
    rw [ite_eq_right skip] at rest
    exact ⟨_,_,_,rest,⟨by simp,by intro i y _ lt hit; simp [lt] at hit,by simp⟩,
      by intro lt; simp [lt],by simp⟩
  | @search pick a hint probe infer choice start =>
    rw [probe] at head
    cases head
    subst w
    rw [ite_eq_left (by rfl)] at rest
    obtain ⟨_,_,seek,next⟩ := bindRun rest
    change (ifIndex rows).run b = _ at seek
    rw [choice] at seek
    cases seek
    cases pick with
    | some i =>
      have later := IfSeed.laterIndex probe choice
      obtain ⟨lt,_,early,rfl⟩ := start
      obtain ⟨_,_,seen,finish⟩ := bindRun next
      rw [early] at seen
      cases seen
      refine ⟨_,_,_,finish,⟨by simp,?_,by simp⟩,?_,by omega⟩
      · intro j y _ bound hit
        by_cases same : j = i
        · subst j
          simp [Array.set!_eq_setIfInBounds,lt] at hit
          subst y
          exact ⟨early,rfl⟩
        rw [Array.set!_eq_setIfInBounds,getElem!_pos _ _ (by simpa using bound),
          Array.getElem_setIfInBounds_ne (by simpa using bound) (Ne.symm same),Array.getElem_map] at hit
        contradiction
      intro size
      rw [Array.set!_eq_setIfInBounds,getElem!_pos _ _ (by simpa using size),
        Array.getElem_setIfInBounds_ne (by simpa using size) (Nat.ne_of_gt later),Array.getElem_map]
    | none =>
      obtain ⟨flag,early,result⟩ := start
      obtain ⟨_,_,seen,finish⟩ := bindRun next
      rw [early] at seen
      cases seen
      cases flag <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at finish
      case true =>
        obtain ⟨rfl,rfl⟩ := result
        exact ⟨_,_,_,finish,⟨by simp,by intro i y _ lt hit; simp [lt] at hit,by simp⟩,
          by intro lt; simp [lt],by simp⟩
      case false =>
        obtain ⟨_,hit,rfl⟩ := result
        obtain ⟨_,_,seen,done⟩ := bindRun finish
        rw [hit] at seen
        cases seen
        refine ⟨_,_,_,done,⟨by simp,by intro i y _ lt hit; simp [lt] at hit,?_⟩,
          by intro lt; simp [lt],by simp⟩
        intro y same
        cases same
        exact ⟨hit,rfl⟩

theorem IfSeed.resume (seed : IfSeed d b w rows last a hint)
    (run : (BodyLayout.Conditions.check d rows sites (ifElse last) w).run b = .ok (v,z)) :
    ∃ first vs prior, (complete d rows sites (ifElse last) (hint,first,vs) prior).run a =
      .ok (v,z) ∧ (0 < rows.size → vs[0]! = none) ∧
      (rows.size = 1 → (prior = none ↔ hint = w)) := by
  obtain ⟨_,_,_,run,_,head,single⟩ := seed.prepared run
  exact ⟨_,_,_,run,head,single⟩

theorem IfChain.prepared (chain : IfChain other rows sites last)
    (seed : IfSeed d b w (#[(e,yes)] ++ rows) last a hint)
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ e yes (some other)) sp) w).run b = .ok (v,z)) :
    ∃ first vs prior, (complete d (#[(e,yes)] ++ rows) sites (ifElse last)
      (hint,first,vs) prior).run a = .ok (v,z) ∧ SeedSlots d b a (#[(e,yes)] ++ rows) last hint vs prior 0 ∧
      vs[0]! = none ∧
      (rows.size = 0 → (prior = none ↔ hint = w)) := by
  rw [Check.exprBodyAt.eq_def] at body
  change (Check.ifExprAt (d+1) (.mk (.if_ e yes (some other)) sp) w).run b = _ at body
  obtain ⟨bs,ss,_,actual,run⟩ := checked body
  obtain ⟨branches,spans,rfl⟩ := actual.unique (.more chain.shared)
  have eq : bs = #[(e,yes)] ++ rows := Array.toList_inj.mp (by simpa using branches)
  have same : ss = sites := Array.toList_inj.mp (List.cons.inj spans).2
  subst bs ss
  obtain ⟨_,_,_,rest,slots,head,single⟩ := seed.prepared run
  exact ⟨_,_,_,rest,slots,head (by simp; omega),fun empty => single (by simp [empty])⟩

theorem IfChain.resume (chain : IfChain other rows sites last)
    (seed : IfSeed d b w (#[(e,yes)] ++ rows) last a hint)
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ e yes (some other)) sp) w).run b = .ok (v,z)) :
    ∃ first vs prior, (complete d (#[(e,yes)] ++ rows) sites (ifElse last)
      (hint,first,vs) prior).run a = .ok (v,z) ∧ vs[0]! = none ∧
      (rows.size = 0 → (prior = none ↔ hint = w)) := by
  obtain ⟨_,_,_,run,_,head,single⟩ := chain.prepared seed body
  exact ⟨_,_,_,run,head,single⟩

variable {i : Nat} {vs : Array (Option V)} {prior : Option V}

/-- The loop only overwrites the slot at the cursor. If there was
no hint yet, a later prefilled slot would contradict its seed hint. -/
theorem SeedSlots.filled (slots : SeedSlots d b a rows last hint vs prior i) (y : V) :
    SeedSlots d b a rows last (some (inferred hint y)) (vs.set! i (some y)) prior (i+1) := by
  refine ⟨by simp [slots.size],?_,?_⟩
  · intro j x later bound hit
    have lt : j < vs.size := by rwa [slots.size]
    rw [Array.set!_eq_setIfInBounds,getElem!_pos _ _ (by simpa using lt),
      Array.getElem_setIfInBounds_ne lt (by omega)] at hit
    obtain ⟨run,eq⟩ := slots.branch j x (by omega) bound (by rwa [getElem!_pos vs j lt])
    exact ⟨run,by rw [eq]; rfl⟩
  intro x hit
  obtain ⟨run,eq⟩ := slots.final x hit
  exact ⟨run,by rw [eq]; rfl⟩

theorem SeedSlots.skipped (slots : SeedSlots d b a rows last hint vs prior i) :
    SeedSlots d b a rows last hint vs prior (i+1) :=
  ⟨slots.size,fun j x later => slots.branch j x (by omega),slots.final⟩

/-- The branch ran either during the initial seed search or just
after its guard. Reuse leaves the current checker state unchanged. -/
inductive BranchCheck (d : Nat) (b a : St) (ty : Check.Ty) (yes : _root_.Surface.Block) :
    St → St → Prop where
  | early {u y} (run : (Check.blockAt d yes none).run b = .ok (y,a))
      (hint : ty = Check.siblingTy y.ty) : BranchCheck d b a ty yes u u
  | current {u y z} (run : (Check.blockAt d yes (some ty)).run u = .ok (y,z)) :
      BranchCheck d b a ty yes u z

theorem BranchCheck.checked {ty} (branch : BranchCheck d b a ty yes u z) :
    ∃ start stop want y, (Check.blockAt d yes want).run start = .ok (y,stop) ∧
      LayoutEq y.ty ty ∧
      ((start = b ∧ stop = a ∧ want = none ∧ u = z) ∨
       (start = u ∧ stop = z ∧ want = some ty)) := by
  cases branch with
  | early run eq =>
    subst ty
    exact ⟨_,_,_,_,run,fun _ _ => siblingLayout.symm,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  | current run => exact ⟨_,_,_,_,run,blockInferred run,.inr ⟨rfl,rfl,rfl⟩⟩

/-- All later guards run in order. A seeded block leaves the loop
state unchanged even though its translation still follows the guard. -/
inductive LaterBranches (d : Nat) (b a : St) (ty : Check.Ty) :
    List BodyLayout.Conditions.Row → St → St → Prop where
  | nil {u : St} : LaterBranches d b a ty [] u u
  | cons {test : SExpr} {yes : _root_.Surface.Block} {rest start mid post finish} {x : V}
      (guard : (Check.exprAt d test (some .bool)).run start = .ok (x,mid))
      (branch : BranchCheck d b a ty yes mid post)
      (more : LaterBranches d b a ty rest post finish) :
      LaterBranches d b a ty ((test,yes)::rest) start finish

theorem SeedSlots.laterBranches {ty count first out}
    (slots : SeedSlots d b a rows last (some ty) vs prior i)
    (bound : i + count ≤ rows.size)
    (run : (BodyLayout.Conditions.loop d rows (List.range' i count) (some ty,first,vs)).run u =
      .ok (out,z)) :
    out.1 = some ty ∧
      LaterBranches d b a ty ((List.range' i count).map fun j => rows[j]!) u z := by
  induction count generalizing i vs u with
  | zero =>
    rw [List.range'_zero,BodyLayout.Conditions.loop,List.forIn_nil] at run
    cases run
    exact ⟨rfl,.nil⟩
  | succ count ih =>
    rw [List.range'_succ,BodyLayout.Conditions.loop,List.forIn_cons] at run
    rw [List.range'_succ,List.map_cons]
    obtain ⟨_,_,row,tail⟩ := bindRun run
    obtain ⟨_,_,guard,branch⟩ := bindRun row
    cases hit : vs[i]! with
    | none =>
      simp only [hit,Option.isNone_none,↓reduceIte] at branch
      obtain ⟨y,_,block,done⟩ := bindRun branch
      cases done
      obtain ⟨eq,rest⟩ := ih (slots.filled y) (by omega) tail
      exact ⟨eq,.cons guard (.current block) rest⟩
    | some y =>
      simp only [hit,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at branch
      cases branch
      obtain ⟨block,eq⟩ := slots.branch i y (by omega) (by omega) hit
      obtain ⟨same,rest⟩ := ih slots.skipped (by omega) tail
      exact ⟨same,.cons guard (.early block (Option.some.inj eq)) rest⟩

theorem laterRows (head : BodyLayout.Conditions.Row) (rows : IfRows) :
    ((List.range' 1 rows.size).map fun j => (#[head] ++ rows)[j]!) = rows.toList := by
  apply List.ext_getElem
  · simp
  intro i hi _
  simp only [List.length_map,List.length_range'] at hi
  rw [List.getElem_map,List.getElem_range']
  simp [Nat.add_comm,hi]

/-- The last expression either ran before the first guard or after
all rows. Only a stripped terminal block changes the checked syntax. -/
inductive FinalCheck (d : Nat) (b a : St) (ty : Check.Ty) (last : SExpr) :
    St → St → V → Prop where
  | early {u : St} {y} (run : (Check.exprAt d (ifElse last) none).run b = .ok (y,a))
      (hint : ty = Check.siblingTy y.ty) : FinalCheck d b a ty last u u y
  | current {u z : St} {y} (run : (Check.exprAt d (ifElse last) (some ty)).run u = .ok (y,z)) :
      FinalCheck d b a ty last u z y

theorem FinalCheck.layout {ty y}
    (check : FinalCheck d b a ty last u z y) : LayoutEq y.ty ty := by
  cases check with
  | early _ eq => subst ty; exact fun _ _ => siblingLayout.symm
  | current run => exact inferredLayout run

/-- Split the first iteration off the committed checker run. The
remaining guards use the final sibling hint, while the block chosen
as seed retains the unhinted check before the first iteration. -/
theorem IfChain.replay {x m y}
    (chain : IfChain other rows sites last)
    (seed : IfSeed d b w (#[(e,yes)] ++ rows) last a hint)
    (guard : (Check.exprAt d e (some .bool)).run a = .ok (x,u))
    (block : (Check.blockAt d yes hint).run u = .ok (y,m))
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ e yes (some other)) sp) w).run b = .ok (v,z)) :
    ∃ post finish alt first thens,
      LaterBranches d b a (inferred hint y) rows.toList m post ∧
      FinalCheck d b a (inferred hint y) last post finish alt ∧
      (BodyLayout.Conditions.close sites first thens alt).run finish = .ok (v,z) := by
  obtain ⟨_,_,prior,run,slots,empty,_⟩ := chain.prepared seed body
  unfold BodyLayout.Conditions.complete at run
  obtain ⟨out,post,steps,finish⟩ := bindRun run
  rw [Array.size_append,show #[(e,yes)].size = 1 from rfl,Nat.add_comm,
    List.range_eq_range',List.range'_succ,BodyLayout.Conditions.loop,List.forIn_cons] at steps
  obtain ⟨_,_,row,rest⟩ := bindRun steps
  obtain ⟨_,_,test,branch⟩ := bindRun row
  have same : (#[(e,yes)] ++ rows)[0]! = (e,yes) := by simp [getElem!_def,← Array.getElem?_toList]
  rw [same] at test
  change (Check.exprAt d e (some .bool)).run a = _ at test
  rw [guard] at test
  cases test
  rw [empty,Option.isNone_none,ite_eq_left rfl] at branch
  obtain ⟨_,_,checked,done⟩ := bindRun branch
  rw [same] at checked
  change (Check.blockAt d yes hint).run u = _ at checked
  rw [block] at checked
  cases checked
  have later : out.1 = some (inferred hint y) ∧
      LaterBranches d b a (inferred hint y) rows.toList m post := by
    rw [← laterRows (e,yes) rows]
    have bound : 0 + 1 + rows.size ≤ (#[(e,yes)] ++ rows).size := by simp
    cases hint <;> cases done <;> exact (slots.filled y).laterBranches bound rest
  obtain ⟨ty,more⟩ := later
  cases prior with
  | none =>
    obtain ⟨_,_,alt,close⟩ := bindRun finish
    rw [ty] at alt
    exact ⟨_,_,_,_,_,more,.current alt,close⟩
  | some r =>
    obtain ⟨_,_,skip,close⟩ := bindRun finish
    cases skip
    obtain ⟨early,h⟩ := slots.final r rfl
    exact ⟨_,_,_,_,_,more,.early early (by rw [h]; rfl),close⟩

/-- The nonterminal alternative in the expression proof has at
least one later row. Retain the original seed state for all rows. -/
theorem IfFirst.flattened {y}
    (first : IfFirst d b w e yes other u hint y) (more : ¬ FinalElse other)
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ e yes (some other)) sp) w).run b = .ok (v,z)) :
    ∃ next arm rest q rows sites last a m post finish alt f vs,
      other = .mk (.if_ next arm (some rest)) q ∧ IfChain rest rows sites last ∧
      IfSeed d b w (#[(e,yes)] ++ (#[(next,arm)] ++ rows)) last a hint ∧
      (∃ x, (Check.exprAt d e (some .bool)).run a = .ok (x,u)) ∧
      (Check.blockAt d yes hint).run u = .ok (y,m) ∧
      LaterBranches d b a (inferred hint y) ((next,arm)::rows.toList) m post ∧
      FinalCheck d b a (inferred hint y) last post finish alt ∧
      (BodyLayout.Conditions.close (#[q] ++ sites) f vs alt).run finish = .ok (v,z) := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,chain,seed,_,_,guard,block⟩ := first.nextRow more
  obtain ⟨_,_,_,_,_,later,final,close⟩ := (IfChain.more chain).replay seed guard block body
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,chain,seed,⟨_,guard⟩,block,by simpa using later,
    final,close⟩

/-- A reused seed installs no local bindings at this iteration.
A fresh branch exits its own scope before the next guard. -/
theorem BranchCheck.transport {ty Γ} (branch : BranchCheck d b a ty yes u z)
    (frame : Frame st u Γ c) : Frame st z Γ c := by
  cases branch with
  | early => exact frame
  | current run => exact frame.transport (blockPreserves run)

theorem LaterBranches.transport {ty Γ rest} (later : LaterBranches d b a ty rest u z)
    (frame : Frame st u Γ c) : Frame st z Γ c := by
  induction later with
  | nil => exact frame
  | cons guard branch _ ih => exact ih (branch.transport (frame.transport (exprPreserves guard)))

/-- Recover the frame at the actual entry to the block, retaining
the execution interval even for a seed from before the first guard. -/
theorem BranchCheck.framed {ty Γ σ} (branch : BranchCheck d b a ty yes u z)
    (initial : Frame st b Γ c) (current : Frame st u Γ c)
    (layout : Front.lay st Front.layDepth ty = some σ) :
    ∃ start stop want y, Frame st start Γ c ∧
      (Check.blockAt d yes want).run start = .ok (y,stop) ∧
      Front.lay st Front.layDepth y.ty = some σ ∧
      ((start = b ∧ stop = a ∧ want = none ∧ u = z) ∨
       (start = u ∧ stop = z ∧ want = some ty)) := by
  obtain ⟨start,stop,want,y,run,eq,origin⟩ := branch.checked
  refine ⟨_,_,_,_,?_,run,(eq _ _).trans layout,origin⟩
  rcases origin with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact initial
  · exact current

theorem FinalCheck.framed {ty y Γ σ} (check : FinalCheck d b a ty last u z y)
    (initial : Frame st b Γ c) (current : Frame st u Γ c)
    (layout : Front.lay st Front.layDepth ty = some σ) :
    ∃ start stop want, Frame st start Γ c ∧
      (Check.exprAt d (ifElse last) want).run start = .ok (y,stop) ∧
      Front.lay st Front.layDepth y.ty = some σ ∧
      ((start = b ∧ stop = a ∧ want = none ∧ u = z) ∨
       (start = u ∧ stop = z ∧ want = some ty)) := by
  have result := (check.layout st Front.layDepth).trans layout
  cases check with
  | early run _ => exact ⟨_,_,_,initial,run,result,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  | current run => exact ⟨_,_,_,current,run,result,.inr ⟨rfl,rfl,rfl⟩⟩

/-- Source prefix of a flattened conditional, before peeling any
terminal wrapper. Keep the spans as well as the rows so repeated
guards can be addressed by position. -/
inductive RowTail (root : SExpr) :
    List BodyLayout.Conditions.Row → List Span → SExpr → Prop where
  | here : RowTail root [] [] root
  | next {pre spans test arm rest pos}
      (prev : RowTail root pre spans (.mk (.if_ test arm (some rest)) pos)) :
      RowTail root (pre ++ [(test,arm)]) (spans ++ [pos]) rest

theorem RowTail.chain {root pre spans}
    (path : RowTail root pre spans other) (suffix : IfChain other rows sites last) :
    BodyLayout.Conditions.Chain root (pre ++ rows.toList) (spans ++ sites.toList)
      (ifElse last) := by
  induction path generalizing rows sites with
  | here => exact suffix.shared
  | next prev ih => simpa using ih (.more suffix)

theorem LaterBranches.snoc {ty pre start mid post test arm x}
    (before : LaterBranches d b a ty pre start u)
    (guard : (Check.exprAt d test (some .bool)).run u = .ok (x,mid))
    (branch : BranchCheck d b a ty arm mid post) :
    LaterBranches d b a ty (pre ++ [(test,arm)]) start post := by
  induction before with
  | nil => exact .cons guard branch .nil
  | cons g h _ ih => exact .cons g h (ih guard)

private theorem captureLoop {α β : Type} {xs : List α} {init out : β}
    {step : α → β → Check.M (ForInStep β)} {k : Focus}
    (h : State k b) (run : (forIn xs init step).run b = .ok (out,z))
    (each : ∀ {k : Focus} {x v a u w}, State k a →
      (step x v).run a = .ok (w,u) → State (save k u) u) :
    State (save k z) z := by
  induction xs generalizing b k init with
  | nil => cases run; exact h.capture rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨w,u,head,tail⟩ := bindRun run
    have next := each h head
    cases w with
    | done => cases tail; exact next
    | yield => exact ih (k := save k u) next tail

/-- The closing loop only stamps nested result types. Save the
observed address after all writes, including repeated stamps. -/
theorem captureJoin {first last} {k : Focus}
    (h : State k b) (active : b.record = true)
    (run : (BodyLayout.Conditions.close sites first vs last).run b = .ok (v,z)) :
    Snapshot k z := by
  refine ⟨?_,((closePass.run (b := true) run).record.trans active)⟩
  unfold BodyLayout.Conditions.close at run
  cases first
  all_goals
    obtain ⟨_,m,fold,more⟩ := bindRun run
    have pre := captureLoop h fold (by
      intro k x v a u w held step
      dsimp only at step
      repeat' first | split at step | cases step
      all_goals exact held.capture rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    obtain ⟨_,_,get,post⟩ := bindRun more
    cases get
    dsimp only at post
    split at post
    · obtain ⟨⟨⟩,_,loop,ret⟩ := bindRun post
      cases ret
      rw [← Array.forIn_toList] at loop
      refine captureLoop (k := save k m) pre loop ?_
      intro k x v a u w held step
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at step
      repeat' first | split at step | cases step
      all_goals exact held.capture rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · cases post; exact pre

local notation "walk" => BodyLimits.Occurrence.visit
variable {k : Focus}

private theorem zeroPart {p : Part} (zero : count k.key.span p = 0) :
    ∃ m, child k (walk m p.node) := by
  unfold count countAt at zero
  split at zero
  · rename_i room
    obtain ⟨m,paid⟩ := room
    exact ⟨m,fun _ => paid.none ByRole.growsVisit⟩
  split at zero <;> contradiction

private theorem unvisitedParts
    (zero : ((parts rows.toList).map (count k.key.span)).sum = 0)
    (final : count k.key.span (.expr (ifElse last)) = 0) :
    Good k rows ∧ Good k (ifElse last) := by
  constructor
  · change Good k rows.toList
    generalize rows.toList = rs at zero ⊢
    induction rs with
    | nil => intro _ mem; contradiction
    | cons pair tail ih =>
      simp only [parts,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
        List.sum_cons,Nat.add_eq_zero_iff] at zero
      obtain ⟨_,test⟩ := zeroPart zero.1
      obtain ⟨_,block⟩ := zeroPart zero.2.1
      exact Good.cons ⟨child.expr test,child.block block⟩ (ih zero.2.2)
  · obtain ⟨_,out⟩ := zeroPart final
    exact child.expr out

/-- Use the shared chain budget to exclude every flattened alternative
and the nested type stamps. This includes a stripped final block. -/
theorem IfChain.away (chain : IfChain other rows sites last)
    (apart : Slots.Apart k.key.span (walk n (.expr other))) :
    Good k rows ∧ Good k sites ∧ Good k (ifElse last) := by
  obtain ⟨xs,ys,run,same⟩ := apart
  have bound := chain.shared.cost k.key.span n xs ys run
  rw [same,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil] at bound
  have none : k.key.span ∉ sites.toList := by
    intro mem
    unfold stamp at bound
    rw [ite_eq_left mem] at bound
    omega
  have zero : ((parts rows.toList).map (count k.key.span)).sum = 0 := by omega
  have final : count k.key.span (.expr (ifElse last)) = 0 := by omega
  obtain ⟨guards,out⟩ := unvisitedParts zero final
  exact ⟨guards,fun _ mem _ eq => none (eq ▸ mem),out⟩

theorem IfChain.stampCost (chain : IfChain other rows sites last) (mem : sp ∈ sites.toList) :
    Cost sp (walk n (.expr other)) 1 := by
  intro x y run
  have paid := chain.shared.cost sp n x y run
  unfold stamp at paid
  rw [ite_eq_left mem] at paid
  omega

/-- A nested join stamp uses the one available occurrence. All
remaining guards, blocks and the final expression are disjoint. -/
theorem IfChain.stampChildren (chain : IfChain other rows sites last)
    (mem : k.key.span ∈ sites.toList) (room : Room k.key.span (walk n (.expr other)) 1) :
    Good k rows ∧ Good k (ifElse last) := by
  have bound := room.bound (chain.shared.cost k.key.span n)
  unfold stamp at bound
  rw [ite_eq_left mem,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil] at bound
  exact unvisitedParts (by omega) (by omega)

private theorem laterRow {i : Nat} (ok : Good k rows) :
    Good k (#[(e,yes)] ++ rows)[i+1]! := by
  have same : (#[(e,yes)] ++ rows)[i+1]! = rows[i]! := by
    simp [getElem!_def,← Array.getElem?_toList]
  rw [same]
  exact Good.arrayBang ok ⟨.inl rfl,.inr rfl⟩

theorem IfSeed.beforeGuard (seed : IfSeed d b w (#[(e,yes)] ++ rows) last a hint)
    (more : Good k rows) (final : Good k (ifElse last))
    (h : State k b) : State k a := by
  cases seed with
  | direct => exact h
  | @search pick _ _ probe _ choice start =>
    cases pick with
    | some i =>
      have later := IfSeed.laterIndex probe choice
      obtain ⟨_,_,early,_⟩ := start
      have ok : Good k (#[(e,yes)] ++ rows)[i]!.2 := by
        cases i with
        | zero => omega
        | succ j => exact (laterRow (i := j) more).2
      exact ((Slots.step d).blockAt _ _ ok h early).1
    | none =>
      obtain ⟨flag,_,alt⟩ := start
      cases flag with
      | true => obtain ⟨rfl,_⟩ := alt; exact h
      | false =>
        obtain ⟨_,early,_⟩ := alt
        exact ((Slots.step d).exprAt _ _ final h early).1

theorem LaterBranches.keepSlot {ty rest}
    (later : LaterBranches d b a ty rest u z) (safe : Good k rest) (h : State k u) :
    State k z := by
  induction later with
  | nil => exact h
  | @cons test arm tail _ _ _ _ _ guard branch _ ih =>
    have head : Good k (test,arm) := safe _ List.mem_cons_self
    have mid := ((Slots.step d).exprAt _ _ head.1 h guard).1
    apply ih (Good.tail safe)
    cases branch with
    | early => exact mid
    | current block => exact ((Slots.step d).blockAt _ _ head.2 mid block).1

/-- A nested conditional is not checked as a standalone expression.
Its final slot comes from the enclosing join after the last branch. -/
theorem IfChain.joinDuring {g y m}
    (chain : IfChain other rows sites last)
    (seed : IfSeed d b w (#[(e,yes)] ++ rows) last a hint)
    (guard : (Check.exprAt d e (some .bool)).run a = .ok (g,u))
    (block : (Check.blockAt d yes hint).run u = .ok (y,m))
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ e yes (some other)) sp) w).run b = .ok (v,z))
    (mem : x.sp ∈ sites.toList) (full : Bool) :
    During b (.mk (.if_ e yes (some other)) sp)
      (if full then Check.exprAt (d+4) (.mk (.if_ e yes (some other)) sp) w
       else Check.exprInnerAt (d+3) (.mk (.if_ e yes (some other)) sp) w) x z := by
  apply encloseEither full (sites := fun n => do
      walk n (.expr e)
      walk n (.block yes)
      walk n (.expr other))
    (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => rfl)
    (fun _ => Cost.seq growsVisit (Cost.seq growsVisit (chain.stampCost mem)))
  intro n mode val endState h active room run
  rw [body] at run
  cases run
  obtain ⟨test,rest⟩ := room.split growsVisit (Cost.seq growsVisit (chain.stampCost mem))
  obtain ⟨arm,suffix⟩ := rest.split growsVisit (chain.stampCost mem)
  obtain ⟨more,final⟩ := chain.stampChildren (k := focus mode x.sp) mem suffix
  have start := seed.beforeGuard more final h
  have testOk : Good (focus mode x.sp) e := child.expr (d := n) fun _ => test.none growsVisit
  have armOk : Good (focus mode x.sp) yes := child.block (d := n) fun _ => arm.none growsVisit
  have mid := ((Slots.step d).exprAt _ _ testOk start guard).1
  have after := ((Slots.step d).blockAt _ _ armOk mid block).1
  obtain ⟨_,finish,_,_,_,later,alt,close⟩ := chain.replay seed guard block body
  have post := later.keepSlot more after
  have ready : State (focus mode x.sp) finish := by
    cases alt with
    | early => exact post
    | current run => exact ((Slots.step d).exprAt _ _ final post run).1
  have on := (((Pass.step (d+2)).exprBodyAt _ _).run (b := true) body).record.trans active
  have snap := captureJoin ready (((closePass.run (b := true) close).record).symm.trans on) close
  exact ⟨snap.1,snap⟩

theorem IfChain.nodeAt (chain : IfChain other rows sites last) (mem : sp ∈ sites.toList) :
    ∃ test arm no pre spans,
      RowTail other pre spans (.mk (.if_ test arm (some no)) sp) := by
  suffices go : ∀ {root pre spans}, RowTail root pre spans other →
      ∃ test arm no ps ss, RowTail root ps ss (.mk (.if_ test arm (some no)) sp) from
    go .here
  induction chain with
  | last => simp at mem
  | more tail ih =>
    intro root pre spans path
    simp only [Array.toList_append,List.cons_append,List.nil_append,List.mem_cons] at mem
    rcases mem with rfl | rest
    · exact ⟨_,_,_,_,_,path⟩
    exact ih rest (.next path)

/-- The first guard may contain the protected slot. Every later
test and every block must be disjoint, even if a block was seeded. -/
private theorem afterTest {i is acc out}
    (run : (loop d rows (i :: is) acc).run b = .ok (out,z))
    (test : ∀ {v m}, (Check.exprAt d rows[i]!.1 (some .bool)).run b = .ok (v,m) → State k m)
    (head : Good k rows[i]!.2) (more : ∀ j ∈ is, Good k rows[j]!) : State k z := by
  induction is generalizing b i acc
  case' cons j js ih =>
    have next {s next} (h : State k s)
        (rest : (BodyLayout.Conditions.loop d rows (j :: js) next).run s = .ok (out,z)) : State k z := by
      have ok := more j List.mem_cons_self
      refine ih rest ?_ ok.2 (fun _ hit => more _ (List.mem_cons_of_mem _ hit))
      intro v m visit
      exact ((Slots.step d).exprAt _ _ ok.1 h visit).1
  all_goals
    rw [BodyLayout.Conditions.loop,List.forIn_cons] at run
    obtain ⟨_,_,row,rest⟩ := bindRun run
    obtain ⟨_,_,guard,branch⟩ := bindRun row
    have saved := test guard
    split at branch
    case' isTrue =>
      obtain ⟨_,_,block,done⟩ := bindRun branch
      have kept := ((Slots.step d).blockAt _ _ head saved block).1
      split at done <;> cases done
    case' isFalse => cases branch
  all_goals first
    | cases rest; assumption
    | exact next (by assumption) rest

private theorem afterIfRows {acc prior}
    (run : (complete d (#[(e,yes)] ++ rows) sites last acc prior).run b = .ok (v,z))
    (stamps : Good k sites) (final : Good k last)
    (keep : ∀ {out s}, (loop d (#[(e,yes)] ++ rows)
      (0 :: (List.range rows.size).map Nat.succ) acc).run b = .ok (out,s) → State k s) :
    State k z := by
  unfold complete at run
  obtain ⟨_,_,steps,rest⟩ := bindRun run
  rw [Array.size_append,show #[(e,yes)].size = 1 from rfl,Nat.add_comm,
    List.range_succ_eq_map] at steps
  have held := keep steps
  cases prior with
  | none =>
    obtain ⟨_,_,alt,finish⟩ := bindRun rest
    exact (closeSafe stamps ((Slots.step d).exprAt _ _ final held alt).1 finish).1
  | some =>
    obtain ⟨_,_,alt,finish⟩ := bindRun rest
    cases alt
    exact (closeSafe stamps held finish).1

theorem afterGuardSlot {acc prior y}
    (run : (complete d (#[(e,yes)] ++ rows) sites last acc prior).run b = .ok (v,z))
    (guard : (Check.exprAt d e (some .bool)).run b = .ok (y,a)) (saved : State k a)
    (head : Good k yes) (more : Good k rows) (stamps : Good k sites)
    (final : Good k last) : State k z := by
  refine afterIfRows run stamps final ?_
  intro out post steps
  exact afterTest (k := k) steps (by
    intro v m first
    have same : (#[(e,yes)] ++ rows)[0]! = (e,yes) := by simp [getElem!_def,← Array.getElem?_toList]
    rw [same] at first
    change (Check.exprAt d e (some .bool)).run b = _ at first
    rw [guard] at first
    cases first
    exact saved) (by simpa [getElem!_def,← Array.getElem?_toList] using head) (by
    intro j hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    exact laterRow more)

/-- The first block is still pending after inference. Once it runs,
every remaining index denotes a later row, even in a flattened chain. -/
theorem afterThenSlot {first vs prior y r m}
    (run : (complete d (#[(e,yes)] ++ rows) sites last (hint,first,vs) prior).run b = .ok (v,z))
    (empty : vs[0]! = none)
    (guard : (Check.exprAt d e (some .bool)).run b = .ok (r,u))
    (block : (Check.blockAt d yes hint).run u = .ok (y,m))
    (saved : State k m) (more : Good k rows) (stamps : Good k sites)
    (final : Good k last) : State k z := by
  refine afterIfRows run stamps final ?_
  intro out post steps
  rw [BodyLayout.Conditions.loop,List.forIn_cons] at steps
  obtain ⟨_,_,row,rest⟩ := bindRun steps
  obtain ⟨_,_,test,branch⟩ := bindRun row
  have same : (#[(e,yes)] ++ rows)[0]! = (e,yes) := by simp [getElem!_def,← Array.getElem?_toList]
  rw [same] at test
  change (Check.exprAt d e (some .bool)).run b = _ at test
  rw [guard] at test
  cases test
  rw [empty,Option.isNone_none,ite_eq_left rfl] at branch
  obtain ⟨_,_,checked,done⟩ := bindRun branch
  rw [same] at checked
  change (Check.blockAt d yes hint).run u = _ at checked
  rw [block] at checked
  cases checked
  have later {acc} (tail : (loop d (#[(e,yes)] ++ rows)
      ((List.range rows.size).map Nat.succ) acc).run m = .ok (out,post)) : State k post := by
    generalize List.range rows.size = is at tail
    cases is with
    | nil => cases tail; exact saved
    | cons j js =>
      rw [List.map_cons] at tail
      have ok := laterRow (e := e) (yes := yes) (i := j) more
      refine afterTest tail (fun h => ((Slots.step d).exprAt _ _ ok.1 saved h).1) ok.2 ?_
      intro i mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact laterRow more
  split at done <;> cases done <;> exact later rest

/-- Anchor the first guard at the state left by the actual inference
seed. The saved slot may belong to a descendant of the guard. -/
theorem Anchored.ifGuard
    (parent : Anchored rs c (d+4) b (.mk (.if_ e yes (some other)) sp) w)
    (start : IfPrefix d b w e yes other a hint)
    (guard : (Check.exprAt d e (some .bool)).run a = .ok (v,u)) :
    Enclosed rs c d a e (some .bool) := by
  have flag := start.preserves.2.2.2.1
  obtain ⟨rows,sites,last,chain,seed⟩ := start
  refine parent.descend (fun _ => ⟨_,_,guard⟩) ?_
  intro full f post slot
  apply encloseEither full (sites := fun n => do
      walk n (.expr e)
      walk n (.block yes)
      walk n (.expr other))
    (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => rfl)
    (fun n => Cost.seq (slot.cost n) (Grows.seq growsVisit growsVisit))
  intro n m y z h active room body
  obtain ⟨_,_,_,rest,_⟩ := chain.resume seed body
  obtain ⟨paid,branches⟩ := room.split (slot.cost n) (Grows.seq growsVisit growsVisit)
  obtain ⟨head,more⟩ := (branches.none (Grows.seq growsVisit growsVisit)).seq growsVisit growsVisit
  have clear {k : Focus} (same : k.key.span = f.sp) :
      Good k yes ∧ Good k rows ∧ Good k sites ∧ Good k (ifElse last) := by
    rw [← same] at head more
    exact ⟨child.block (d := n) fun _ => head,chain.away more⟩
  obtain ⟨_,rowsPre,_,lastPre⟩ := clear (k := focus m f.sp) rfl
  have ready := seed.beforeGuard rowsPre lastPre h
  obtain ⟨saved,snap⟩ := slot.keep ready (flag.trans active) paid guard
  obtain ⟨yesPost,rowsPost,stamps,lastPost⟩ := clear (k := save (focus m f.sp) post) rfl
  exact ⟨afterGuardSlot rest guard saved yesPost rowsPost stamps lastPost,snap⟩

/-- With no further conditions there is no later then-block to seed
inference. The only possible early value is the final alternative. -/
theorem IfPrefix.terminal (start : IfPrefix d b w e yes other a hint)
    (stop : FinalElse other) :
    (a = b ∧ hint = w) ∨ (w = none ∧ ∃ y,
      (Check.exprAt d (ifElse other) none).run b = .ok (y,a) ∧
      hint = some (Check.siblingTy y.ty)) := by
  obtain ⟨rows,_,last,chain,seed⟩ := start
  obtain ⟨rfl,rfl⟩ := chain.final stop
  cases seed with
  | direct => exact .inl ⟨rfl,rfl⟩
  | @search pick _ _ probe infer choice first =>
    subst w
    cases pick with
    | some i =>
      have later := IfSeed.laterIndex (rows := #[(e,yes)] ++ #[]) probe choice
      obtain ⟨lt,_⟩ := first
      change i < 1 at lt
      omega
    | none =>
      obtain ⟨flag,_,result⟩ := first
      cases flag with
      | true => exact .inl result
      | false => exact .inr ⟨rfl,result⟩

/-- Identify the guard input from the selected alternative. An early
alternative supplies the sibling hint, a late one preserves the input. -/
theorem ElsePosition.guardInput {y t result m}
    (pos : ElsePosition d b w yes other u hint y a t result)
    (start : IfPrefix d b w e yes other m hint) (stop : FinalElse other) :
    (t = none ∧ (Check.exprAt d (ifElse other) none).run b = .ok (result,m)) ∨
      (t = some (inferred hint y) ∧ m = b) := by
  have exactStart := start.terminal stop
  cases pos with
  | early infer seed run =>
    rcases exactStart with ⟨_,same⟩ | ⟨_,_,hit,_⟩
    · rw [same,infer] at seed
      contradiction
    rw [run] at hit
    cases hit
    exact .inl ⟨rfl,run⟩
  | later order _ _ =>
    rcases exactStart with ⟨same,_⟩ | ⟨infer,_,_,seed⟩
    · exact .inr ⟨rfl,same⟩
    rw [order,infer] at seed
    contradiction

/-- A terminal conditional always checks its first block. The last
alternative is skipped precisely when the seed already supplied it. -/
private theorem terminalLoop {first vs prior m y r}
    (run : (complete d #[(e,yes)] #[] last (hint,first,vs) prior).run b = .ok (v,z))
    (empty : vs[0]! = none)
    (guard : (Check.exprAt d e (some .bool)).run b = .ok (r,u))
    (block : (Check.blockAt d yes hint).run u = .ok (y,m)) :
    (prior ≠ none → Closing #[] m z) ∧
    (prior = none → ∃ out s, (Check.exprAt d last (some (inferred hint y))).run m =
      .ok (out,s) ∧ Closing #[] s z) := by
  unfold complete at run
  obtain ⟨acc,s,step,rest⟩ := bindRun run
  rw [BodyLayout.Conditions.loop,show List.range #[(e,yes)].size = [0] from rfl,
    List.forIn_cons] at step
  obtain ⟨_,_,row,tail⟩ := bindRun step
  obtain ⟨_,_,test,branch⟩ := bindRun row
  change (Check.exprAt d e (some .bool)).run b = _ at test
  rw [guard] at test
  cases test
  rw [empty,Option.isNone_none,ite_eq_left rfl] at branch
  obtain ⟨_,_,checked,done⟩ := bindRun branch
  change (Check.blockAt d yes hint).run u = _ at checked
  rw [block] at checked
  cases checked
  have same : s = m ∧ acc.1 = some (inferred hint y) := by
    cases hint <;> cases done <;> cases tail <;> exact ⟨rfl,rfl⟩
  obtain ⟨rfl,ty⟩ := same
  cases prior with
  | none =>
    obtain ⟨_,_,visit,finish⟩ := bindRun rest
    rw [ty] at visit
    exact ⟨fun bad => (bad rfl).elim,fun _ => ⟨_,_,visit,_,_,_,_,finish⟩⟩
  | some =>
    obtain ⟨_,_,skip,finish⟩ := bindRun rest
    cases skip
    exact ⟨fun _ => ⟨_,_,_,_,finish⟩,by intro bad; cases bad⟩

theorem IfPrefix.finish {r y m}
    (start : IfPrefix d b w e yes other a hint) (stop : FinalElse other)
    (guard : (Check.exprAt d e (some .bool)).run a = .ok (r,u))
    (block : (Check.blockAt d yes hint).run u = .ok (y,m))
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ e yes (some other)) sp) w).run b = .ok (v,z)) :
    (hint ≠ w → Closing #[] m z) ∧
    (hint = w → ∃ out s, (Check.exprAt d (ifElse other) (some (inferred hint y))).run m =
      .ok (out,s) ∧ Closing #[] s z) := by
  obtain ⟨_,_,_,chain,seed⟩ := start
  obtain ⟨_,_,_,rest,empty,pending⟩ := chain.resume seed body
  cases chain with
  | more => exact (stop _ _ _ rfl).elim
  | last =>
    obtain ⟨early,late⟩ := terminalLoop (e := e) (yes := yes) rest empty guard block
    exact ⟨fun ne => early (mt (pending rfl).mp ne),fun eq => late ((pending rfl).mpr eq)⟩

private theorem terminalClose (endCheck : Closing #[] b z)
    (h : State k b) : State k z := by
  obtain ⟨_,_,_,_,close⟩ := endCheck
  exact (closeSafe (by intro _ mem; contradiction) h close).1

/-- A seed must survive the guard and then-block. A pending alternative
instead receives the state left by those two checks. -/
theorem ElsePosition.keep {y t result post mode i}
    (pos : ElsePosition d b w yes other u hint y a t result)
    (first : IfFirst d b w e yes other u hint y) (stop : FinalElse other)
    (slot : Nested d a (ifElse other) t x post)
    (h : State (focus mode x.sp) b) (active : b.record = true)
    (test : Slots.Apart x.sp (walk n (.expr e)))
    (head : Slots.Apart x.sp (walk n (.block yes)))
    (paid : Room x.sp (walk i (.expr (ifElse other))) 1)
    (body : (Check.exprBodyAt (d+2) (.mk (.if_ e yes (some other)) sp) w).run b = .ok (v,z)) :
    State (save (focus mode x.sp) post) z ∧ Snapshot (focus mode x.sp) post := by
  have onEntry := (pos.preserves first).2.2.2.1.trans active
  obtain ⟨_,_,_,start,guard,block⟩ := first
  have input := pos.guardInput start stop
  have finish := start.finish stop guard block body
  cases pos with
  | early infer seed _ =>
    rcases input with ⟨_,run⟩ | ⟨bad,_⟩
    · obtain ⟨saved,snap⟩ := slot.keep h active paid run
      have mid := ((Slots.step d).exprAt _ _
        (by exact child.expr (d := n) fun _ => test) saved guard).1
      have kept := ((Slots.step d).blockAt _ _
        (by exact child.block (d := n) fun _ => head) mid block).1
      exact ⟨terminalClose (finish.1 (by rw [infer,seed]; simp)) kept,snap⟩
    · cases bad
  | later order checked _ =>
    rcases input with ⟨bad,_⟩ | ⟨_,rfl⟩
    · cases bad
    rw [checked] at block
    cases block
    have mid := ((Slots.step d).exprAt _ _
      (by exact child.expr (d := n) fun _ => test) h guard).1
    have ready := ((Slots.step d).blockAt _ _
      (by exact child.block (d := n) fun _ => head) mid checked).1
    obtain ⟨_,_,run,close⟩ := finish.2 order
    obtain ⟨saved,snap⟩ := slot.keep ready onEntry paid run
    exact ⟨terminalClose close saved,snap⟩

/-- The source walk also visits the empty block wrapper when present.
The shared chain budget still pays for the exact tail checked by ifElse. -/
theorem Anchored.terminalElse {y t result}
    (parent : Anchored rs c (d+4) b (.mk (.if_ e yes (some other)) sp) w)
    (first : IfFirst d b w e yes other u hint y) (stop : FinalElse other)
    (pos : ElsePosition d b w yes other u hint y a t result) :
    Enclosed rs c d a (ifElse other) t := by
  obtain ⟨_,run,_⟩ := pos.checked first
  refine parent.descend (fun _ => ⟨_,_,run⟩) ?_
  intro full f post slot
  have chain : Chain other [] [] (ifElse other) := .last stop
  have budget (n : Nat) : Cost f.sp (walk n (.expr other))
      (count f.sp (.expr (ifElse other))) := by
    simpa [stamp,parts] using chain.cost f.sp n
  have paid (n : Nat) : Cost f.sp (walk n (.expr other)) 1 :=
    (budget n).weaker (countPositive slot.cost)
  apply encloseEither full (sites := fun n => do
      walk n (.expr e)
      walk n (.block yes)
      walk n (.expr other))
    (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => rfl)
    (fun n => Cost.seq growsVisit (Cost.seq growsVisit (paid n)))
  intro n m v z h active room body
  obtain ⟨test,branches⟩ := room.split growsVisit (Cost.seq growsVisit (paid n))
  obtain ⟨head,alt⟩ := branches.split growsVisit (paid n)
  obtain ⟨_,inside⟩ := countRoom (alt.bound (budget n))
  exact pos.keep first stop slot h active (test.none growsVisit) (head.none growsVisit) inside body

theorem DirectParent.fallback {y t result}
    (parent : ValuePath rs c (d+4) b (.mk (.if_ e yes (some other)) sp) w n)
    (first : IfFirst d b w e yes other u hint y) (direct : DirectElse other)
    (pos : ElsePosition d b w yes other u hint y a t result) :
    DirectParent rs c d a other t := by
  have edge := DirectParent.terminalElse parent first direct.1 pos
  rwa [direct.2] at edge

theorem DirectParent.ifElseTail {y t result p q tail}
    (parent : ValuePath rs c (d+4) b
      (.mk (.if_ e yes (some (.mk (.block (.mk [] tail p)) q))) sp) w n)
    (first : IfFirst d b w e yes (.mk (.block (.mk [] tail p)) q) u hint y)
    (pos : ElsePosition d b w yes (.mk (.block (.mk [] tail p)) q) u hint y a t result) :
    DirectParent rs c d a tail t :=
  .terminalElse parent first (by intro _ _ _ eq; cases eq) pos

end Conditionals

section NamedBlocks
open BodyHistory BodyHistory.Slots
variable {tail : SExpr} {ss : List SStmt} {cx : Cx} {t : Option Check.Ty} {k : Nat} {z : St}

theorem NameVisit.sameCaller (pos : NameVisit d tail w c b ss n cx a e t k) :
    BodyStmt.caller cx = BodyStmt.caller c := by
  induction pos with
  | tailValue | rhs => rfl
  | later _ move _ ih => exact ih.trans (BodyStmt.moveCaller move)

/-- The annotation fixes the input state and hint for a right-hand side.
Every later visit starts after the exact binding selected by the path. -/
theorem LetPosition.checked (pos : LetPosition d tail w b ss a e t)
    (run : (BodyStmt.values d w ss tail).run b = .ok (v,z)) :
    ∃ y s, (Check.exprAt d e t).run a = .ok (y,s) := by
  induction pos with
  | tailValue =>
    simp only [BodyStmt.values,List.forIn_nil,pure_bind] at run
    exact ⟨_,_,run⟩
  | rhs read =>
    obtain ⟨_,head,_⟩ := BodyStmt.valuesCons run
    obtain ⟨_,_,⟨_,_,_,ann,expr,_,_⟩⟩ := BodyStmt.rhsRun head
    rw [read] at ann
    cases ann
    exact ⟨_,_,expr⟩
  | later head _ ih =>
    obtain ⟨_,first,rest⟩ := BodyStmt.valuesCons run
    rw [head] at first
    cases first
    exact ih rest

theorem LetPosition.cost (pos : LetPosition d tail w b ss a e t)
    (slot : Nested d a e t x u) (i : Nat) : Cost x.sp (suffixSites i ss tail) 1 := by
  induction pos with
  | tailValue => rw [suffixNil]; exact slot.cost i
  | rhs =>
    rw [suffixCons,statements]
    exact Cost.seq (Cost.seq growsVisit
      (Cost.seq (growsOpt fun _ => growsVisit) (slot.cost i))) growsSuffix
  | later _ _ ih => rw [suffixCons]; exact Cost.seq growsStmt (ih slot)

private theorem afterBinding {stmt i} {f : Focus}
    (run : (BodyStmt.binding d stmt).run b = .ok ((),z))
    (clear : Slots.Apart f.key.span (statements i stmt)) (h : State f b) : State f z :=
  (afterHead (act := false) (stmt := stmt) (d := d) (child.stmt fun _ => clear) h run).1

/-- A value block may have no expected type, even on a successful run. -/
private theorem afterValues {f : Focus} {i}
    (run : (BodyStmt.values d w ss tail).run b = .ok (v,z))
    (clear : Slots.Apart f.key.span (suffixSites i ss tail)) (h : State f b) : State f z := by
  induction ss generalizing b with
  | nil =>
    simp only [BodyStmt.values,List.forIn_nil,pure_bind] at run
    rw [suffixNil] at clear
    exact ((Slots.step d).exprAt _ _ (child.expr fun _ => clear) h run).1
  | cons stmt ss ih =>
    obtain ⟨_,head,rest⟩ := BodyStmt.valuesCons run
    rw [suffixCons] at clear
    obtain ⟨front,back⟩ := clear.seq growsStmt growsSuffix
    exact ih rest back (afterBinding head front h)

theorem LetPosition.keep {i m} (pos : LetPosition d tail w b ss a e t)
    (slot : Nested d a e t x u) (h : State (focus m x.sp) b) (active : b.record = true)
    (room : Room x.sp (suffixSites i ss tail) 1)
    (run : (BodyStmt.values d w ss tail).run b = .ok (v,z)) :
    State (save (focus m x.sp) u) z ∧ Snapshot (focus m x.sp) u := by
  have onChild := pos.progress.record.trans active
  clear active
  induction pos with
  | tailValue =>
    simp only [BodyStmt.values,List.forIn_nil,pure_bind] at run
    rw [suffixNil] at room
    exact slot.keep h onChild room run
  | @rhs _ _ ann _ _ _ _ _ read =>
    obtain ⟨_,head,rest⟩ := BodyStmt.valuesCons run
    obtain ⟨_,_,⟨_,_,_,actual,expr,_,pat⟩⟩ := BodyStmt.rhsRun head
    rw [read] at actual
    cases actual
    rw [suffixCons,statements] at room
    have grows := growsOpt (sp := x.sp) (o := ann)
      (f := fun y => BodyLimits.Occurrence.visit i (.ty y)) fun _ => growsVisit
    have pair := Cost.seq grows (slot.cost i)
    obtain ⟨front,back⟩ := room.split (Cost.seq growsVisit pair) growsSuffix
    obtain ⟨ty,rhs⟩ := (front.split growsVisit pair).2.split grows (slot.cost i)
    have ok : Good (focus m x.sp) ann := fun _ mem =>
      child.ty (d := i) fun _ => (ty.none grows).opt _ mem
    have pre := (optMap ok (fun te good => (Slots.step d).tyAt te good) h read).1
    obtain ⟨saved,snap⟩ := slot.keep pre onChild rhs expr
    exact ⟨afterValues rest (back.none growsSuffix)
      ((Slots.step d).letPatternAt _ _ _ saved pat).1,snap⟩
  | later head pos ih =>
    obtain ⟨_,first,rest⟩ := BodyStmt.valuesCons run
    rw [head] at first
    cases first
    rw [suffixCons] at room
    obtain ⟨front,back⟩ := room.split growsStmt (pos.cost slot i)
    exact ih slot (afterBinding head (front.none growsStmt) h) back rest onChild

variable {start : St} {p : Span}

private theorem enteredValues (enter : Check.enter.run start = .ok ((),b))
    (run : (Check.blockAt (d+1) (.mk ss tail p) w).run start = .ok (v,z)) :
    ∃ y s, (BodyStmt.values d w ss tail).run b = .ok (y,s) ∧
      Check.leave.run s = .ok ((),z) := by
  rw [BodyStmt.blockRun] at run
  obtain ⟨_,_,entered,loop,exit⟩ := scopeRun run
  rw [enter] at entered
  cases entered
  obtain ⟨_,_,values,last⟩ := bindRun loop
  cases last
  exact ⟨_,_,values,exit⟩

theorem LetPosition.blockCost (pos : LetPosition d tail w b ss a e t)
    (slot : Nested d a e t x u) (i : Nat) :
    Cost x.sp (BodyLimits.Occurrence.visit i (.block (.mk ss tail p))) 1 := by
  cases i with
  | zero => intro _ _ bad; contradiction
  | succ i => rw [blockSites]; exact pos.cost slot i

theorem LetPosition.blockKeep {i m} (pos : LetPosition d tail w b ss a e t)
    (enter : Check.enter.run start = .ok ((),b)) (slot : Nested d a e t x u)
    (h : State (focus m x.sp) start) (active : start.record = true)
    (room : Room x.sp (BodyLimits.Occurrence.visit i (.block (.mk ss tail p))) 1)
    (run : (Check.blockAt (d+1) (.mk ss tail p) w).run start = .ok (v,z)) :
    State (save (focus m x.sp) u) z ∧ Snapshot (focus m x.sp) u := by
  obtain ⟨_,_,values,exit⟩ := enteredValues enter run
  cases i with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ i =>
    rw [blockSites] at room
    have flag := (Pass.Safe.enter.progress (b := true) enter).record.trans active
    obtain ⟨saved,snap⟩ := pos.keep (i := i) slot (Safe.enter h enter).1 flag room values
    exact ⟨(Safe.leave saved exit).1,snap⟩

theorem Anchored.letPosition
    (parent : Anchored rs c (d+4) start (.mk (.block (.mk ss tail p)) sp) w)
    (enter : Check.enter.run start = .ok ((),b))
    (pos : LetPosition d tail w b ss a e t) : Enclosed rs c d a e t := by
  refine parent.descend ?_ ?_
  · intro _ _ body
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    obtain ⟨_,_,values,_⟩ := enteredValues enter body
    exact pos.checked values
  intro full f post slot
  apply encloseEither full (sites := fun i => BodyLimits.Occurrence.visit i (.block (.mk ss tail p)))
    (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => rfl) (pos.blockCost slot)
  intro i m y out h active room body
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  exact pos.blockKeep enter slot h active room body

theorem Anchored.blockChild
    (parent : Anchored rs c (d+4) start (.mk (.block (.mk ss tail p)) sp) w)
    (enter : Check.enter.run start = .ok ((),b))
    (pos : NameVisit d tail w c b ss n cx a e t k) : Enclosed rs cx d a e t :=
  (parent.letPosition enter pos.position).scope pos.sameCaller

/-- The first then-block has its own lexical scope. The checker can
seed a later branch before the guard, but never this block. -/
theorem Anchored.thenPosition {test other hint y}
    (parent : Anchored rs c (d+5) start
      (.mk (.if_ test (.mk ss tail p) (some other)) sp) w)
    (first : IfFirst (d+1) start w test (.mk ss tail p) other u hint y)
    (enter : Check.enter.run u = .ok ((),b))
    (pos : LetPosition d tail hint b ss a e t) : Enclosed rs c d a e t := by
  have flag := first.preserves.2.2.2.1
  obtain ⟨_,_,_,⟨rows,sites,last,chain,seed⟩,guard,block⟩ := first
  obtain ⟨_,_,values,_⟩ := enteredValues enter block
  refine parent.descend (fun _ => pos.checked values) ?_
  intro full f post slot
  apply encloseEither full (sites := fun i => do
      BodyLimits.Occurrence.visit i (.expr test)
      BodyLimits.Occurrence.visit i (.block (.mk ss tail p))
      BodyLimits.Occurrence.visit i (.expr other))
    (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => rfl)
    (fun i => Cost.seq growsVisit (Cost.seq (pos.blockCost slot i) growsVisit))
  intro i m r endState h active room body
  obtain ⟨_,_,_,rest,empty,_⟩ := chain.resume seed body
  obtain ⟨testRoom,branches⟩ := room.split growsVisit (Cost.seq (pos.blockCost slot i) growsVisit)
  obtain ⟨paid,more⟩ := branches.split (pos.blockCost slot i) growsVisit
  have clear {q : Focus} (same : q.key.span = f.sp) :
      Good q rows ∧ Good q sites ∧ Good q (ifElse last) := by
    have away := more.none growsVisit
    rw [← same] at away
    exact chain.away away
  obtain ⟨rowsPre,_,lastPre⟩ := clear (q := focus m f.sp) rfl
  have ready := seed.beforeGuard rowsPre lastPre h
  have ok : Good (focus m f.sp) test := child.expr (d := i) fun _ => testRoom.none growsVisit
  have pre := ((Slots.step (d+1)).exprAt _ _ ok ready guard).1
  obtain ⟨saved,snap⟩ := pos.blockKeep enter slot pre (flag.trans active) paid block
  obtain ⟨rowsPost,stamps,lastPost⟩ := clear (q := save (focus m f.sp) post) rfl
  exact ⟨afterThenSlot rest empty guard block saved rowsPost stamps lastPost,snap⟩

theorem Anchored.ifThen {test other hint y}
    (parent : Anchored rs c (d+5) start
      (.mk (.if_ test (.mk ss tail p) (some other)) sp) w)
    (first : IfFirst (d+1) start w test (.mk ss tail p) other u hint y)
    (enter : Check.enter.run u = .ok ((),b))
    (pos : NameVisit d tail hint c b ss n cx a e t k) : Enclosed rs cx d a e t :=
  (parent.thenPosition first enter pos.position).scope pos.sameCaller

end NamedBlocks

section BinaryPairs
open BodyHistory BodyHistory.Slots
variable {l r : SExpr} {p q y : V} {z : St}

private theorem oppositePair (left : LeftFirst b l r) (right : RightFirst b l r y w) :
    False := by
  obtain ⟨_,_,lhs,rhs,no,first⟩ := left
  cases right with
  | literal test yes =>
    rw [rhs] at test
    cases test
    exact no yes
  | context x y _ yes =>
    rw [lhs] at x
    rw [rhs] at y
    cases x
    cases y
    exact first yes

private theorem rightHint {t} (first : RightFirst b l r y w)
    (second : RightFirst b l r y t) : w = t := by
  cases first with
  | literal probe yes hint =>
    cases second with
    | literal _ _ other => exact hint.trans other.symm
    | context _ check no =>
      rw [probe] at check
      cases check
      exact (no yes).elim
  | context _ probe no =>
    cases second with
    | context => rfl
    | literal check yes =>
      rw [probe] at check
      cases check
      exact (no yes).elim

theorem PairOrder.leftRuns (pair : PairOrder d b l r p q z) (first : LeftFirst b l r) :
    ∃ v a, (Check.exprAt d l none).run b = .ok (v,a) ∧
      (Check.pairRhsAt d v r).run a = .ok ((p,q),z) := by
  cases pair with
  | left _ lhs rhs => exact ⟨_,_,lhs,rhs⟩
  | inferred other | literal other => exact (oppositePair first other).elim

/-- A literal may get a bit-vector hint from the right. The saved
state is the exit of the left check even when the pair is joined. -/
theorem PairOrder.rightRun (pair : PairOrder d b l r p q z) (first : RightFirst b l r y w)
    (rhs : (Check.exprAt d r none).run b = .ok (y,a)) :
    ∃ v, (Check.exprAt d l w).run a = .ok (v,z) := by
  cases pair with
  | left other => exact (oppositePair other first).elim
  | inferred other check lhs =>
    rw [rhs] at check
    cases check
    rw [rightHint first other]
    exact ⟨_,lhs⟩
  | literal other check lhs join =>
    rw [rhs] at check
    cases check
    rw [rightHint first other,joinedState join]
    exact ⟨_,lhs⟩

variable {op : BinaryOp}

/-- Both exits include the same body check. Keep its actual input
when recovering operand order, including a nested intrinsic exit. -/
theorem Anchored.bodyRun (parent : Anchored rs c (d+2) b e w) :
    ∃ v z, (Check.exprBodyAt d e w).run b = .ok (v,z) := by
  obtain ⟨full,⟨v,z,check⟩,_⟩ := parent
  have run : BodyLayout.ValueRun d b e w z := by
    cases full
    · exact ⟨_,.inr check⟩
    · exact ⟨_,.inl check⟩
  obtain ⟨_,_,body,_⟩ := run.body
  exact ⟨_,_,body⟩

theorem Anchored.pairChecks
    (parent : Anchored rs c (d+6) b (.mk (.binary op l r) sp) w)
    (kind : UsesPair op l w) : ∃ p q z, PairOrder d b l r p q z := by
  obtain ⟨_,_,body⟩ := parent.bodyRun
  obtain ⟨_,_,_,pair,_⟩ := kind.body body
  exact ⟨_,_,_,pairOrder pair⟩

/-- pairRhsAt runs the inner check without the expected-value wrapper. -/
theorem Anchored.pairSibling
    (parent : Anchored rs c (d+8) b (.mk (.binary op l r) sp) w)
    (kind : UsesPair op l w) (order : LeftFirst b l r)
    (lhs : (Check.exprAt (d+2) l none).run b = .ok (v,a)) :
    Anchored rs c (d+2) a r (some (Check.siblingTy v.ty)) := by
  obtain ⟨_,_,_,pair⟩ := parent.pairChecks kind
  obtain ⟨_,_,left,rhs⟩ := pair.leftRuns order
  rw [lhs] at left
  cases left
  rw [Check.pairRhsAt.eq_def] at rhs
  obtain ⟨_,_,inner,_⟩ := bindRun rhs
  exact parent.sibling kind order lhs inner

open BodyLayout.Operand
local notation "walk" => BodyLimits.Occurrence.visit

/-- Split the source occurrences left to right, even when the right
operand supplies the hint and runs before the protected left slot. -/
theorem Anchored.pairLeft {t}
    (parent : Anchored rs c (d+6) b (.mk (.binary op l r) sp) w)
    (kind : UsesPair op l w) (pos : PairPosition d b l r true a l t) :
    Enclosed rs c d a l t := by
  refine parent.descend ?_ ?_
  · intro v z body
    obtain ⟨_,_,_,pair,_⟩ := kind.body body
    cases pos with
    | lhs order =>
      obtain ⟨_,_,lhs,_⟩ := (pairOrder pair).leftRuns order
      exact ⟨_,_,lhs⟩
    | inferred order rhs =>
      obtain ⟨_,lhs⟩ := (pairOrder pair).rightRun order rhs
      exact ⟨_,_,lhs⟩
  intro full f post slot
  have form : Pair l r (.mk (.binary op l r) sp) := .binary
  apply encloseEither full (sites := fun i => walk i (.expr l) >>= fun _ => walk i (.expr r))
    (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => form.walks)
    (fun i => Cost.seq (slot.cost i) growsVisit)
  intro i m v z h active room body
  obtain ⟨left,right⟩ := room.split (slot.cost i) growsVisit
  obtain ⟨_,_,_,pair,finish⟩ := kind.body body
  have away {k : Focus} (eq : k.key.span = f.sp) : Good k r :=
    child.expr (d := i) fun _ => by rw [eq]; exact right.none growsVisit
  have close := BodyLayout.Arguments.frame ((Pass.step (d+1)).binaryValuesAt _ _ _ _)
    (fun {_} => (Slots.step (d+1)).binaryValuesAt _ _ _ _) finish
  cases pos with
  | lhs order =>
    obtain ⟨_,_,lhs,rhs⟩ := (pairOrder pair).leftRuns order
    obtain ⟨saved,snap⟩ := slot.keep h active left lhs
    exact ⟨close.safe ((Slots.step d).pairRhsAt _ _ (away rfl) saved rhs).1,snap⟩
  | inferred order rhs =>
    obtain ⟨_,lhs⟩ := (pairOrder pair).rightRun order rhs
    have pre := BodyLayout.Operand.interval rhs Index.Good.none
    obtain ⟨saved,snap⟩ := slot.keep (pre.safe (away rfl) h)
      (pre.progress.record.trans active) left lhs
    exact ⟨close.safe saved,snap⟩

/-- In a right-first pair the left check receives the inferred hint.
Its final join leaves the saved right-hand slot untouched. -/
theorem Anchored.pairRight {t}
    (parent : Anchored rs c (d+6) b (.mk (.binary op l r) sp) w)
    (kind : UsesPair op l w) (order : RightFirst b l r y t)
    (rhs : (Check.exprAt d r none).run b = .ok (y,a)) :
    Enclosed rs c d b r none := by
  refine parent.descend (fun _ => ⟨_,_,rhs⟩) ?_
  intro full f post slot
  have form : Pair l r (.mk (.binary op l r) sp) := .binary
  apply encloseEither full (sites := fun i => walk i (.expr l) >>= fun _ => walk i (.expr r))
    (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => form.walks)
    (fun i => Cost.seq growsVisit (slot.cost i))
  intro i m v z h active room body
  obtain ⟨left,right⟩ := room.split growsVisit (slot.cost i)
  obtain ⟨_,_,_,pair,finish⟩ := kind.body body
  obtain ⟨_,lhs⟩ := (pairOrder pair).rightRun order rhs
  obtain ⟨saved,snap⟩ := slot.keep h active right rhs
  have away : Good (save (focus m f.sp) post) l :=
    child.expr (d := i) fun _ => left.none growsVisit
  have held := ((Slots.step d).exprAt _ _ away saved lhs).1
  exact ⟨((Slots.step (d+1)).binaryValuesAt _ _ _ _ held finish).1,snap⟩

theorem Anchored.paired {left t}
    (parent : Anchored rs c (d+6) b (.mk (.binary op l r) sp) w)
    (kind : UsesPair op l w) (pos : PairPosition d b l r left a e t) :
    Anchored rs c d a e t := by
  cases pos with
  | lhs order => exact (parent.pairLeft kind (.lhs order)).anchored
  | inferred order rhs => exact (parent.pairLeft kind (.inferred order rhs)).anchored
  | rhs order rhs => exact (parent.pairRight kind order rhs).anchored
  | sibling order lhs =>
    obtain ⟨_,_,_,rfl,_⟩ := traceExpr lhs
    exact parent.pairSibling kind order lhs

theorem Anchored.scope {child : Cx} (site : Anchored rs c d b e w)
    (same : BodyStmt.caller child = BodyStmt.caller c) : Anchored rs child d b e w := by
  obtain ⟨full,checked,_,_,_,_,root,lift⟩ := site
  exact ⟨full,checked,_,_,_,_,root.scope same,lift⟩

theorem DirectParent.operand {left t}
    (parent : ValuePath rs c (d+6) b (.mk (.binary op l r) sp) w n)
    (kind : Paired op l) (pos : PairPosition d b l r left a e t) :
    DirectParent rs c d a e t := .paired parent (.inl kind) pos rfl

theorem DirectParent.compared {left t}
    (parent : ValuePath rs c (d+6) b (.mk (.binary op l r) sp) w n)
    (kind : ComparisonOp op) (pos : PairPosition d b l r left a e t) :
    DirectParent rs c d a e t := .paired parent (.inr (.inl kind)) pos rfl

/-- Subset translation adds a temporary, leaving the committed
caller unchanged. The checker still runs the ordinary pair. -/
theorem DirectParent.subset {t}
    (parent : ValuePath rs c (d+6) b (.mk (.binary .le l r) sp) w n)
    (pos : PairPosition d b l r true a l t) :
    DirectParent rs c.deeper d a l t := .paired parent (.inr (.inl (.inr rfl))) pos rfl

theorem DirectParent.typedOrder {left t}
    (parent : ValuePath rs c (d+6) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (infer : (w.map Check.isSetOrSeq).getD false ≠ true)
    (atomic : sameLeft op l ≠ true) (pos : PairPosition d b l r left a e t) :
    DirectParent rs c d a e t :=
  .paired parent (.inr (.inr ⟨kind,atomic,infer⟩)) pos rfl

end BinaryPairs

section Flattened
open BodyHistory BodyHistory.Slots BodyLayout.Operand
local notation "walk" => BodyLimits.Occurrence.visit
variable {l r : SExpr} {op : BinaryOp} {i j : Nat} {z : St}

/-- A flattened prefix is an interval, even when it does not have an
exprAt of its own. Use the replay spine to preserve the incoming slot. -/
theorem Anchored.foldRight {flat t}
    (parent : Anchored rs c (d+4) b (.mk (.binary op l r) sp) w)
    (prefixRun : BodyLayout.StatementSlot.Spine flat op d j b l a)
    (right : ∀ {y s}, (Check.exprBodyAt (d+2) (.mk (.binary op l r) sp) w).run b = .ok (y,s) →
      ∃ v, (Check.exprAt d r t).run a = .ok (v,s)) :
    Enclosed rs c d a r t := by
  refine parent.descend ?_ ?_
  · intro _ _ body
    obtain ⟨_,run⟩ := right body
    exact ⟨_,_,run⟩
  intro full f post slot
  have form : Pair l r (.mk (.binary op l r) sp) := .binary
  apply encloseEither full (sites := fun i => walk i (.expr l) >>= fun _ => walk i (.expr r))
    (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => form.walks)
    (fun i => Cost.seq growsVisit (slot.cost i))
  intro n m y s h active room body
  obtain ⟨_,run⟩ := right body
  obtain ⟨away,paid⟩ := room.split growsVisit (slot.cost n)
  have pre := intervalSpine prefixRun.visits
  have clear : Good (focus m f.sp) l := child.expr (d := n) fun _ => away.none growsVisit
  exact slot.keep (pre.safe clear h) (pre.progress.record.trans active) paid run

/-- Implication may have an implication on the left without flattening
it. The parent supplies the ordinary depth in that case. -/
theorem Spine.sameExit (left : Spine op d i b e a) (other : Spine op d j b e z)
    (ordinary : op = .implies → i = d) (regular : op = .implies → j = d) : a = z := by
  induction left generalizing j z with
  | leaf atomic run =>
    cases other with
    | leaf _ seen => rw [run] at seen; cases seen; rfl
    | branch =>
      rcases atomic with eq | atom
      · have := regular eq; omega
      exact (atom _ _ _ rfl).elim
  | branch rule left right ih =>
    cases other with
    | leaf atomic =>
      rcases atomic with eq | atom
      · have := ordinary eq; omega
      exact (atom _ _ _ rfl).elim
    | branch next prev last =>
      cases ih prev rule next
      rw [right] at last
      cases last
      rfl

theorem Anchored.logicRight
    (parent : Anchored rs c (d+4) b (.mk (.binary op l r) sp) w)
    (kind : Logical op) (ordinary : op = .implies → j = d)
    (left : Spine op d j b l a) : Enclosed rs c d a r (some .bool) := by
  apply parent.foldRight (.logical left)
  intro _ _ body
  obtain ⟨_,depth,_,tree⟩ := logicRun kind body
  cases depth
  cases tree with
  | branch regular prev run =>
    cases left.sameExit prev ordinary regular
    exact ⟨_,run⟩

/-- The first operand fixes the scalar type for every right check.
Consequently a replay of the same prefix agrees on both type and exit. -/
theorem ArithSpine.sameExit {t t' y} (left : ArithSpine op d t i b e v a)
    (other : ArithSpine op d t' j b e y z) : t = t' ∧ a = z := by
  induction left generalizing j y z t' with
  | leaf atomic run ty =>
    cases other with
    | leaf _ seen same =>
      rw [run] at seen
      cases seen
      exact ⟨Option.some.inj (ty.symm.trans same),rfl⟩
    | branch => exact (atomic (by cases op <;> rfl)).elim
  | branch left right _ _ ih =>
    cases other with
    | leaf atomic => exact (atomic (by cases op <;> rfl)).elim
    | branch prev last =>
      obtain ⟨rfl,rfl⟩ := ih prev
      rw [right] at last
      cases last
      exact ⟨rfl,rfl⟩

theorem Anchored.arithRight {t}
    (parent : Anchored rs c (d+4) b (.mk (.binary op l r) sp) w)
    (kind : Arithmetic op) (chain : sameLeft op l = true)
    (left : ArithSpine op d t j b l v a) : Enclosed rs c d a r (some t) := by
  apply parent.foldRight (.arithmetic left)
  intro _ _ body
  obtain ⟨_,_,pair | ⟨_,_,depth,tree⟩⟩ := arithmeticRun kind body
  · exact (pair.1 chain).elim
  cases depth
  cases tree with
  | branch prev run =>
    obtain ⟨rfl,rfl⟩ := left.sameExit prev
    exact ⟨_,run⟩

/-- A skipped accumulator has a checker interval but no expression
wrapper. Retain the actual enclosing boundary for writes in that interval. -/
def FoldSite (rs : BodyLimits.RequestRoots st) (c : Cx) (b z : St) (e : SExpr) : Prop :=
  ∃ i s parent hint, CallerBoundary rs c i s parent hint ∧
    ∀ {x : SExpr} {u : St}, (∀ n, Cost x.sp (walk n (.expr e)) 1) →
      (∀ {n m}, State (focus m x.sp) b → b.record = true →
        Room x.sp (walk n (.expr e)) 1 →
        State (save (focus m x.sp) u) z ∧ Snapshot (focus m x.sp) u) →
      Nested i s parent hint x u

theorem FoldSite.enclosed (site : FoldSite rs c b z e)
    (run : (Check.exprAt d e w).run b = .ok (v,z)) : Enclosed rs c d b e w := by
  obtain ⟨_,_,_,_,root,lift⟩ := site
  refine ⟨⟨_,_,run⟩,_,_,_,_,root,?_⟩
  intro x u slot
  exact lift slot.cost fun h active room => slot.keep h active room run

/-- A later operand can be checked directly or against a typed
accumulator. Its interval includes any subsequent value check. -/
def FoldStep (a z : St) (r : SExpr) : Prop :=
  ∀ {k : Focus}, Good k r → State k a → State k z

theorem FoldStep.full (run : (Check.exprAt d r w).run a = .ok (v,z)) :
    FoldStep a z r := fun good h => ((Slots.step d).exprAt _ _ good h run).1

theorem FoldStep.typed {p q y s}
    (pair : (TypedOp.next op d w v r).run a = .ok ((p,q),s))
    (combine : (Check.binaryValuesAt d op p q sp).run s = .ok (y,z)) :
    FoldStep a z r := fun good h =>
  ((Slots.step d).binaryValuesAt _ _ _ _ (typedNext good h pair) combine).1

/-- Both actual and skipped parents expose the same two source intervals.
Keep their enclosing caller while separating source order from check order. -/
def PairSite (rs : BodyLimits.RequestRoots st) (c : Cx) (b z : St) (l r : SExpr) : Prop :=
  ∃ i s parent hint, CallerBoundary rs c i s parent hint ∧
    ∀ {x : SExpr} {u : St}, (∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1) →
      (∀ {n m}, State (focus m x.sp) b → b.record = true →
        Room x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 →
        State (save (focus m x.sp) u) z ∧ Snapshot (focus m x.sp) u) →
      Nested i s parent hint x u

theorem Anchored.children
    (parent : Anchored rs c (d+2) b (.mk (.binary op l r) sp) w)
    (body : (Check.exprBodyAt d (.mk (.binary op l r) sp) w).run b = .ok (v,z)) :
    PairSite rs c b z l r := by
  obtain ⟨full,_,_,_,_,_,root,lift⟩ := parent
  refine ⟨_,_,_,_,root,?_⟩
  intro f post cost keep
  apply lift
  have form : Pair l r (.mk (.binary op l r) sp) := .binary
  apply encloseEither full (sites := fun i => walk i (.expr l) >>= fun _ => walk i (.expr r))
    (by rintro (_|i) s out miss <;> cases miss <;> rfl) (fun _ => form.walks)
    cost
  intro n m out s h active room other
  rw [body] at other
  cases other
  exact keep h active room

theorem FoldSite.children
    (site : FoldSite rs c b z (.mk (.binary op l r) sp)) : PairSite rs c b z l r := by
  obtain ⟨_,_,_,_,root,lift⟩ := site
  refine ⟨_,_,_,_,root,?_⟩
  intro f post cost keep
  have form : Pair l r (.mk (.binary op l r) sp) := .binary
  refine lift (form.enclose (x := f) cost).1 ?_
  rintro (_|n) m h active room
  · obtain ⟨_,_,bad,_⟩ := room; contradiction
  rw [form.walks] at room
  exact keep h active (room.split growsAdd (cost n)).2

theorem PairSite.left
    (site : PairSite rs c b z l r)
    (right : FoldStep a z r) : FoldSite rs c b a l := by
  obtain ⟨_,_,_,_,root,lift⟩ := site
  refine ⟨_,_,_,_,root,?_⟩
  intro f post cost keep
  refine lift (fun i => Cost.seq (cost i) growsVisit) ?_
  intro n m h active room
  obtain ⟨paid,away⟩ := room.split (cost n) growsVisit
  obtain ⟨saved,snap⟩ := keep h active paid
  have clear : Good (save (focus m f.sp) post) r :=
    child.expr (d := n) fun _ => away.none growsVisit
  exact ⟨right clear saved,snap⟩

theorem PairSite.right (site : PairSite rs c b z l r)
    (pre : FoldStep b a l) (flag : a.record = b.record) : FoldSite rs c a z r := by
  obtain ⟨_,_,_,_,root,lift⟩ := site
  refine ⟨_,_,_,_,root,?_⟩
  intro f post cost keep
  refine lift (fun i => Cost.seq growsVisit (cost i)) ?_
  intro n m h active room
  obtain ⟨away,paid⟩ := room.split growsVisit (cost n)
  have clear : Good (focus m f.sp) l := child.expr (d := n) fun _ => away.none growsVisit
  exact keep (pre clear h) (flag.trans active) paid

theorem Anchored.foldLeft
    (parent : Anchored rs c (d+2) b (.mk (.binary op l r) sp) w)
    (body : (Check.exprBodyAt d (.mk (.binary op l r) sp) w).run b = .ok (v,z))
    (right : FoldStep a z r) : FoldSite rs c b a l :=
  (parent.children body).left right

theorem Anchored.logicLeft
    (parent : Anchored rs c (d+4) b (.mk (.binary op l r) sp) w)
    (kind : Logical op) (left : Spine op d d b l a) :
    Enclosed rs c d b l (some .bool) := by
  obtain ⟨_,_,body⟩ := parent.bodyRun
  obtain ⟨_,depth,_,tree⟩ := logicRun kind body
  cases depth
  cases tree with
  | branch regular prev run =>
    cases left.sameExit prev (fun _ => rfl) regular
    cases left with
    | leaf _ first => exact (parent.foldLeft body (FoldStep.full run)).enclosed first

theorem FoldSite.left
    (site : FoldSite rs c b z (.mk (.binary op l r) sp))
    (right : FoldStep a z r) : FoldSite rs c b a l := site.children.left right

theorem FoldSite.right (site : FoldSite rs c b z (.mk (.binary op l r) sp))
    (pre : Interval b a l) : FoldSite rs c a z r :=
  site.children.right (fun good h => pre.safe good h) pre.progress.record

/-- Follow an arbitrary number of skipped left nodes. Keep the actual
prefix tree so a later right visit can recover its precise input. -/
theorem FoldSite.logicalPrefix (site : FoldSite rs c b z e)
    (tree : Spine op d j b e z) (flat : op ≠ .implies) (pos : ArithPrefix op x e) :
    ∃ i a, Spine op d i b x a ∧ FoldSite rs c b a x := by
  induction pos generalizing j z with
  | here => exact ⟨_,_,tree,site⟩
  | left _ ih =>
    cases tree with
    | leaf atomic => exact ((atomic.resolve_left flat) _ _ _ rfl).elim
    | branch _ prev right => exact ih (site.left (FoldStep.full right)) prev

theorem FoldSite.arithmeticPrefix {t} (site : FoldSite rs c b z e)
    (tree : ArithSpine op d t j b e v z) (pos : ArithPrefix op x e) :
    ∃ i y a, ArithSpine op d t i b x y a ∧ FoldSite rs c b a x := by
  induction pos generalizing j v z with
  | here => exact ⟨_,_,_,tree,site⟩
  | left _ ih =>
    cases tree with
    | leaf atomic => exact (atomic (by cases op <;> rfl)).elim
    | branch prev right => exact ih (site.left (FoldStep.full right)) prev

theorem VisitPath.logicalFlat {hint}
    (path : VisitPath rs c false (d+4) b (.mk (.binary op l r) sp) hint n)
    (kind : Logical op) : op = .and ∨ op = .or := by
  rcases kind with h | h | h
  · exact .inl h
  · exact .inr h
  subst op
  generalize eq : false = actual at path
  cases path <;> try contradiction
  case typedPrefix =>
    rename_i prev _
    cases prev <;> cases (by assumption : TypedOp .implies)
  case arithLeft =>
    rename_i left
    cases left with
    | leaf => simp at eq
    | branch => cases (by assumption : Arithmetic .implies)
  case logicLeft =>
    rename_i left
    cases left with
    | leaf => simp at eq
    | branch =>
      have bad : BinaryOp.implies = .implies → d + 4 = d := by assumption
      have := bad rfl
      omega

/-- The ancestor has the same checker depth as the skipped node.
Recover its checked left prefix at that depth, not at translation fuel. -/
theorem VisitPath.logicalSite {hint}
    (path : VisitPath rs c false (d+4) b (.mk (.binary op l r) sp) hint n)
    (kind : Logical op) (parents : ∀ {e t m}, ValuePath rs c (d+4) b e t m →
      Anchored rs c (d+4) b e t) :
    ∃ z, Spine op d (d+4) b (.mk (.binary op l r) sp) z ∧
      FoldSite rs c b z (.mk (.binary op l r) sp) := by
  have flat := path.logicalFlat kind
  obtain ⟨_,_,_,_,_,_,depth,parent,pos⟩ := path.flatParent rfl (.inr flat)
    (ArithPrefix.here (by cases op <;> rfl))
  cases depth
  have root := parents parent
  obtain ⟨_,_,body⟩ := root.bodyRun
  obtain ⟨_,same,_,tree⟩ := logicRun kind body
  cases same
  cases tree with
  | branch _ prev right =>
    have ne : op ≠ .implies := by rcases flat with rfl | rfl <;> decide
    obtain ⟨_,_,target,site⟩ := (root.foldLeft body (FoldStep.full right)).logicalPrefix prev ne pos
    cases target with
    | leaf atomic => exact ((atomic.resolve_left ne) _ _ _ rfl).elim
    | branch rule left last => exact ⟨_,.branch rule left last,site⟩

theorem VisitPath.arithmeticSite {hint}
    (path : VisitPath rs c false (d+4) b (.mk (.binary op l r) sp) hint n)
    (kind : Arithmetic op) (parents : ∀ {e t m}, ValuePath rs c (d+4) b e t m →
      Anchored rs c (d+4) b e t) :
    ∃ t y z, ArithSpine op d t (d+4) b (.mk (.binary op l r) sp) y z ∧
      FoldSite rs c b z (.mk (.binary op l r) sp) := by
  obtain ⟨_,_,_,_,_,_,depth,parent,pos⟩ := path.flatParent rfl (.inl kind)
    (ArithPrefix.here (by cases op <;> rfl))
  cases depth
  have root := parents parent
  obtain ⟨_,_,body⟩ := root.bodyRun
  obtain ⟨_,_,pair | ⟨_,_,same,tree⟩⟩ := arithmeticRun kind body
  · exact (pair.1 pos.same).elim
  cases same
  cases tree with
  | branch prev right =>
    obtain ⟨_,_,_,target,site⟩ := (root.foldLeft body (FoldStep.full right)).arithmeticPrefix prev pos
    cases target with
    | leaf atomic => exact (atomic (by cases op <;> rfl)).elim
    | branch left last ty join => exact ⟨_,_,_,.branch left last ty join,site⟩

variable {actual : Bool}

theorem VisitGap.logicLeft (gap : VisitGap rs c d b l (some .bool))
    (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
    (kind : Logical op) (left : Spine op d d b l a) : False := by
  cases actual with
  | true => exact gap.missing ((gap.parents (by omega) parent).logicLeft kind left).anchored
  | false =>
    obtain ⟨_,tree,site⟩ := parent.logicalSite kind (gap.parents (by omega))
    cases tree with
    | branch regular prev run =>
      cases left.sameExit prev (fun _ => rfl) regular
      cases left with
      | leaf _ lhs => exact gap.missing ((site.left (FoldStep.full run)).enclosed lhs).anchored

theorem VisitGap.logicRight (gap : VisitGap rs c d a r (some .bool))
    (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
    (kind : Logical op) (ordinary : op = .implies → j = d)
    (left : Spine op d j b l a) : False := by
  cases actual with
  | true =>
    exact gap.missing ((gap.parents (by omega) parent).logicRight kind ordinary left).anchored
  | false =>
    obtain ⟨_,tree,site⟩ := parent.logicalSite kind (gap.parents (by omega))
    cases tree with
    | branch regular prev run =>
      cases left.sameExit prev ordinary regular
      have pre := intervalSpine (BodyLayout.StatementSlot.Spine.logical left).visits
      exact gap.missing ((site.right pre).enclosed run).anchored

theorem VisitGap.arithLeft {t} (gap : VisitGap rs c d b l none)
    (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
    (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
    (left : ArithSpine op d t d b l v a) : False := by
  cases actual with
  | true =>
    cases left with
    | leaf atomic => exact atomic (chain rfl)
  | false =>
    obtain ⟨_,_,_,tree,site⟩ := parent.arithmeticSite kind (gap.parents (by omega))
    cases tree with
    | branch prev run =>
      obtain ⟨rfl,rfl⟩ := left.sameExit prev
      cases left with
      | leaf _ lhs => exact gap.missing ((site.left (FoldStep.full run)).enclosed lhs).anchored

theorem VisitGap.arithRight {t} (gap : VisitGap rs c d a r (some t))
    (parent : VisitPath rs c actual (d+4) b (.mk (.binary op l r) sp) w n)
    (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
    (left : ArithSpine op d t j b l v a) : False := by
  cases actual with
  | true =>
    exact gap.missing ((gap.parents (by omega) parent).arithRight kind (chain rfl) left).anchored
  | false =>
    obtain ⟨_,_,_,tree,site⟩ := parent.arithmeticSite kind (gap.parents (by omega))
    cases tree with
    | branch prev run =>
      obtain ⟨rfl,rfl⟩ := left.sameExit prev
      have pre := intervalSpine (BodyLayout.StatementSlot.Spine.arithmetic left).visits
      exact gap.missing ((site.right pre).enclosed run).anchored

theorem FoldSite.typedPrefix (site : FoldSite rs c b z e)
    (tree : TypedOp.Spine op d w b e v z) (pos : ArithPrefix op x e) :
    ∃ y a, TypedOp.Spine op d w b x y a ∧ FoldSite rs c b a x := by
  induction pos generalizing v z with
  | here => exact ⟨_,_,tree,site⟩
  | left inside ih =>
    cases tree with
    | start atomic => exact (atomic inside.same).elim
    | extend prev pair combine => exact ih (site.left (FoldStep.typed pair combine)) prev

theorem VisitPath.typedSite
    (path : VisitPath rs c false (d+5) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (parents : ∀ {e m}, ValuePath rs c (d+5) b e w m →
      Anchored rs c (d+5) b e w) :
    ∃ y z, TypedOp.Spine op d w b (.mk (.binary op l r) sp) y z ∧
      FoldSite rs c b z (.mk (.binary op l r) sp) := by
  obtain ⟨_,_,_,_,_,depth,parent,pos⟩ := path.typedAncestor rfl kind
    (ArithPrefix.here (by cases op <;> rfl))
  cases depth
  have root := parents parent
  obtain ⟨_,_,body⟩ := root.bodyRun
  obtain ⟨_,same,tree⟩ := TypedOp.recover kind body
  cases same
  cases tree with
  | start atomic => exact (atomic pos.same).elim
  | extend prev pair combine =>
    exact (root.foldLeft body (FoldStep.typed pair combine)).typedPrefix prev pos

theorem VisitPath.typedPair
    (path : VisitPath rs c actual (d+5) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (parents : ∀ {e m}, ValuePath rs c (d+5) b e w m →
      Anchored rs c (d+5) b e w) :
    ∃ y z, TypedOp.Spine op d w b (.mk (.binary op l r) sp) y z ∧
      PairSite rs c b z l r := by
  cases actual with
  | false =>
    obtain ⟨_,_,tree,site⟩ := path.typedSite kind parents
    exact ⟨_,_,tree,site.children⟩
  | true =>
    have root := parents path
    obtain ⟨_,_,body⟩ := root.bodyRun
    obtain ⟨_,same,tree⟩ := TypedOp.recover kind body
    cases same
    exact ⟨_,_,tree,root.children body⟩

/-- A kept expectation checks both operands in source order. A later
right operand starts at the unique exit of its typed prefix. -/
theorem VisitGap.typedLeft (gap : VisitGap rs c d b l (w.map (Check.operandTy op)))
    (parent : VisitPath rs c actual (d+5) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (keep : (w.map Check.isSetOrSeq).getD false = true)
    (atomic : sameLeft op l ≠ true) : False := by
  obtain ⟨_,_,tree,site⟩ := parent.typedPair kind (gap.parents (by omega))
  cases tree with
  | extend left => exact atomic (spineSame left)
  | start _ pair combine =>
    cases (TypedOp.values kind combine).1
    rw [TypedOp.first,ite_eq_left keep] at pair
    obtain ⟨_,_,lhs,rest⟩ := bindRun pair
    obtain ⟨_,_,rhs,done⟩ := bindRun rest
    cases done
    exact gap.missing ((site.left (FoldStep.full rhs)).enclosed lhs).anchored

theorem VisitGap.typedRight (gap : VisitGap rs c d a r (some (Check.operandTy op v.ty)))
    (parent : VisitPath rs c actual (d+5) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (keep : (w.map Check.isSetOrSeq).getD false = true)
    (prev : (sameLeft op l ≠ true ∧
      (Check.exprAt d l (w.map (Check.operandTy op))).run b = .ok (v,a)) ∨
      TypedOp.Spine op d w b l v a) : False := by
  obtain ⟨_,_,tree,site⟩ := parent.typedPair kind (gap.parents (by omega))
  cases tree with
  | start atomic pair combine =>
    cases (TypedOp.values kind combine).1
    rcases prev with ⟨_,lhs⟩ | left
    · rw [TypedOp.first,ite_eq_left keep] at pair
      obtain ⟨_,_,first,rest⟩ := bindRun pair
      rw [lhs] at first
      cases first
      obtain ⟨_,_,rhs,done⟩ := bindRun rest
      cases done
      have flag := (((Pass.step d).exprAt _ _).run (b := true) lhs).record
      exact gap.missing ((site.right (FoldStep.full lhs) flag).enclosed rhs).anchored
    · exact atomic (spineSame left)
  | extend other pair combine =>
    cases (TypedOp.values kind combine).1
    rcases prev with ⟨atomic,_⟩ | left
    · exact atomic (spineSame other)
    obtain ⟨rfl,rfl⟩ := left.sameExit other
    rw [TypedOp.next,ite_eq_left keep] at pair
    obtain ⟨_,_,rhs,done⟩ := bindRun pair
    cases done
    have pre : FoldStep b a l := fun good h => typedChildren left good.ofExpr h
    exact gap.missing ((site.right pre left.progress.record).enclosed rhs).anchored

/-- The join following a sibling check changes the pair of values,
but the inner check already ended at the exit state of the pair. -/
theorem FoldSite.sibling {p q} (site : FoldSite rs c a z r)
    (rhs : (Check.pairRhsAt (d+2) v r).run a = .ok ((p,q),z)) :
    Anchored rs c (d+2) a r (some (Check.siblingTy v.ty)) := by
  rw [Check.pairRhsAt.eq_def] at rhs
  obtain ⟨_,_,inner,join⟩ := bindRun rhs
  cases joinedState join
  obtain ⟨_,_,_,_,root,lift⟩ := site
  refine ⟨false,⟨_,_,inner⟩,_,_,_,_,root,?_⟩
  intro x u slot
  exact lift slot.cost fun h active room => slot.keep h active room inner

/-- In a right-first pair the checker runs the source intervals in
reverse. The left slot needs the incoming state after the right check. -/
theorem PairSite.inferred {t y} (site : PairSite rs c b z l r)
    (rhs : (Check.exprAt d r none).run b = .ok (y,a))
    (lhs : (Check.exprAt d l t).run a = .ok (v,z)) : Enclosed rs c d a l t := by
  suffices FoldSite rs c a z l from this.enclosed lhs
  obtain ⟨_,_,_,_,root,lift⟩ := site
  refine ⟨_,_,_,_,root,?_⟩
  intro f post cost keep
  refine lift (fun i => Cost.seq (cost i) growsVisit) ?_
  intro n m h active room
  obtain ⟨paid,away⟩ := room.split (cost n) growsVisit
  have clear : Good (focus m f.sp) r := child.expr (d := n) fun _ => away.none growsVisit
  have flag := (((Pass.step d).exprAt _ _).run (b := true) rhs).record
  exact keep (FoldStep.full rhs clear h) (flag.trans active) paid

theorem PairSite.firstRight {t y} (site : PairSite rs c b z l r)
    (rhs : (Check.exprAt d r none).run b = .ok (y,a))
    (lhs : (Check.exprAt d l t).run a = .ok (v,z)) : Enclosed rs c d b r none := by
  suffices FoldSite rs c b a r from this.enclosed rhs
  obtain ⟨_,_,_,_,root,lift⟩ := site
  refine ⟨_,_,_,_,root,?_⟩
  intro f post cost keep
  refine lift (fun i => Cost.seq growsVisit (cost i)) ?_
  intro n m h active room
  obtain ⟨away,paid⟩ := room.split growsVisit (cost n)
  obtain ⟨saved,snap⟩ := keep h active paid
  have clear : Good (save (focus m f.sp) post) l :=
    child.expr (d := n) fun _ => away.none growsVisit
  exact ⟨FoldStep.full lhs clear saved,snap⟩

theorem PairSite.ordered {p q left t} (site : PairSite rs c b z l r)
    (pair : PairOrder d b l r p q z) (pos : PairPosition d b l r left a e t) :
    Anchored rs c d a e t := by
  cases pos with
  | lhs order =>
    obtain ⟨_,_,lhs,rhs⟩ := pair.leftRuns order
    have step : FoldStep _ z r := fun good h => ((Slots.step d).pairRhsAt _ _ good h rhs).1
    exact ((site.left step).enclosed lhs).anchored
  | sibling order lhs =>
    obtain ⟨_,_,_,rfl,_⟩ := traceExpr lhs
    obtain ⟨_,_,first,rhs⟩ := pair.leftRuns order
    rw [lhs] at first
    cases first
    have flag := (((Pass.step _).exprAt _ _).run (b := true) lhs).record
    exact (site.right (FoldStep.full lhs) flag).sibling rhs
  | inferred order rhs =>
    obtain ⟨_,lhs⟩ := pair.rightRun order rhs
    exact (site.inferred rhs lhs).anchored
  | rhs order rhs =>
    obtain ⟨_,lhs⟩ := pair.rightRun order rhs
    exact (site.firstRight rhs lhs).anchored

theorem VisitGap.typedOrder {left t} (gap : VisitGap rs c d a e t)
    (parent : VisitPath rs c actual (d+6) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (infer : (w.map Check.isSetOrSeq).getD false ≠ true)
    (atomic : sameLeft op l ≠ true) (pos : PairPosition d b l r left a e t) : False := by
  obtain ⟨_,_,tree,site⟩ := parent.typedPair kind (gap.parents (by omega))
  cases tree with
  | extend left => exact atomic (spineSame left)
  | start _ pair combine =>
    cases (TypedOp.values kind combine).1
    rw [TypedOp.first,ite_eq_right infer] at pair
    exact gap.missing (site.ordered (pairOrder pair) pos)

theorem VisitGap.typedSibling (gap : VisitGap rs c (d+2) a r (some (Check.siblingTy v.ty)))
    (parent : VisitPath rs c actual (i+5) b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) (prev : TypedOp.Sibling op w b l r i (d+2) v a) : False := by
  cases prev with
  | head atomic infer order lhs =>
    exact gap.typedOrder parent kind infer atomic (.sibling order lhs)
  | later infer left =>
    obtain ⟨_,_,tree,site⟩ := parent.typedPair kind (gap.parents (by omega))
    cases tree with
    | start atomic => exact atomic (spineSame left)
    | extend other pair combine =>
      cases (TypedOp.values kind combine).1
      obtain ⟨rfl,rfl⟩ := left.sameExit other
      rw [TypedOp.next,ite_eq_right infer] at pair
      have pre : FoldStep b a l := fun good h => typedChildren left good.ofExpr h
      exact gap.missing ((site.right pre left.progress.record).sibling pair)

end Flattened

theorem VisitGap.noDirect (gap : VisitGap rs c d b e w) : ¬ DirectParent rs c d b e w := by
  intro edge
  cases edge with
  | single parent form scan => exact gap.single parent form scan
  | arm parent first row scope =>
    exact gap.missing (((gap.parents (by omega) parent).arm first row).scope scope.sameCaller).anchored
  | scrutinee parent => exact gap.missing (gap.parents (by omega) parent).scrutinee.anchored
  | field parent => exact gap.missing (gap.parents (by omega) parent).field.anchored
  | indexed parent => exact gap.missing (gap.parents (by omega) parent).indexed.anchored
  | indexKey parent base dom =>
    exact gap.missing ((gap.parents (by omega) parent).indexKey base dom).anchored
  | endpoint parent pos => exact gap.missing ((gap.parents (by omega) parent).endpoint pos).anchored
  | logicLeft parent kind left => exact gap.logicLeft parent kind left
  | logicRight parent kind ordinary left => exact gap.logicRight parent kind ordinary left
  | arithLeft parent kind chain left => exact gap.arithLeft parent kind chain left
  | arithRight parent kind chain left => exact gap.arithRight parent kind chain left
  | paired parent kind pos same =>
    exact gap.missing (((gap.parents (by omega) parent).paired kind pos).scope same)
  | item parent pos => exact gap.missing ((gap.parents (by omega) parent).item pos).anchored
  | memberBound parent order pos =>
    exact gap.missing ((gap.parents (by omega) parent).memberBound order pos).anchored
  | probe parent order =>
    exact gap.missing ((gap.parents (by cases order <;> omega) parent).memberProbe order)
  | container parent order =>
    exact gap.missing ((gap.parents (by omega) parent).memberContainer order).anchored
  | mapElement parent pos same =>
    exact gap.missing (((gap.parents (by omega) parent).mapElement pos).scope same).anchored
  | ifThen parent first enter pos =>
    exact gap.missing ((gap.parents (by omega) parent).ifThen first enter pos).anchored
  | blockChild parent enter pos =>
    exact gap.missing ((gap.parents (by omega) parent).blockChild enter pos).anchored
  | terminalElse parent first stop pos =>
    exact gap.missing ((gap.parents (by omega) parent).terminalElse first stop pos).anchored
  | ifGuard parent start guard =>
    exact gap.missing ((gap.parents (by omega) parent).ifGuard start guard).anchored
  | seqFilter parent enter scope =>
    subst c
    exact gap.missing ((gap.parents (by omega) parent).seqFilter enter).anchored
  | seqValue parent enter guard scope =>
    subst c
    exact gap.missing ((gap.parents (by omega) parent).seqValue enter guard).anchored
  | seqElement parent pos checked =>
    exact gap.missing ((gap.parents (by omega) parent).seqElement pos checked).anchored
  | setElement parent pos checked =>
    exact gap.missing ((gap.parents (by omega) parent).setElement pos checked).anchored
  | memberElement parent order pos checked =>
    exact gap.missing ((gap.parents (by omega) parent).memberElement order pos checked).anchored

/-- A struct argument is either an explicit initializer or the spread
base. A held field uses the same checker input under a temporary. -/
def StructSlot (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (a : St) (e : SExpr) (t : Option Check.Ty) : Prop :=
  ∃ outer sp b p args gs base w n m,
    Anchored rs c (d+4) b (.mk (.struct p args gs base) sp) w ∧
    Slot outer sp (d+4) b (.struct p args gs base) w n d a e t m

theorem VisitGap.argument {i kind t m y z} (gap : VisitGap rs c d a e t)
    (parent : ValuePath rs c i b (.mk kind sp) w (n+1))
    (pos : Slot c sp i b kind w n d a e t m)
    (checked : (Check.exprAt d e t).run a = .ok (y,z)) : StructSlot rs c d a e t := by
  have original := pos
  cases pos with
  | initializer | written | spread =>
    exact ⟨_,_,_,_,_,_,_,_,_,_,gap.parents (by omega) parent,original⟩
  | fallback first last pos => exact (gap.noDirect (.fallback parent first last pos)).elim
  | entry pos => exact (gap.noDirect (.mapElement parent pos rfl)).elim
  | seq pos => exact (gap.noDirect (.seqElement parent pos checked)).elim
  | set pos _ => exact (gap.noDirect (.setElement parent pos checked)).elim
  | member order _ pos => exact (gap.noDirect (.memberElement parent order pos checked)).elim

theorem Slot.structDepth {i p args gs base t m}
    (pos : Slot c sp i b (.struct p args gs base) w n d a e t m) : i = d+4 := by
  cases pos <;> rfl

set_option maxHeartbeats 1600000 in
/-- Exhaust the checker visits. Only the two struct positions can still
account for a first missing boundary. -/
theorem VisitGap.remaining (gap : VisitGap rs c (d+2) b e w)
    (path : ValuePath rs c (d+2) b e w n) : StructSlot rs c (d+2) b e w := by
  unfold ValuePath at path
  generalize actual : true = use at path
  cases path with
  | root checked entry pos => exact (gap.missing (pos.boundary checked entry).enclosed.anchored).elim
  | predicate site => exact (gap.missing (Boundary.predicate site.path).enclosed.anchored).elim
  | guard site => exact (gap.missing (Boundary.action (.guard site.path)).enclosed.anchored).elim
  | guardLet site => exact (gap.missing (Boundary.matching site.path).enclosed.anchored).elim
  | returned site ordinary miss =>
    exact (gap.missing (Boundary.action (.returned site.path ordinary miss)).enclosed.anchored).elim
  | seqFilter parent _ enter => exact (gap.noDirect (.seqFilter parent enter rfl)).elim
  | seqValue parent _ enter guard => exact (gap.noDirect (.seqValue parent enter guard rfl)).elim
  | ifGuard parent _ start check => exact (gap.noDirect (.ifGuard parent start check)).elim
  | ifElseTail parent _ _ first pos => exact (gap.noDirect (.ifElseTail parent first pos)).elim
  | ifThen parent _ depth first enter pos =>
    cases depth
    exact (gap.noDirect (.ifThen parent first enter pos)).elim
  | blockChild parent _ enter pos => exact (gap.noDirect (.blockChild parent enter pos)).elim
  | stored parent | getterReceiver parent => exact (gap.noDirect (.field parent)).elim
  | item parent _ pos => exact (gap.noDirect (.item parent pos)).elim
  | argument parent _ pos checked => exact gap.argument parent pos checked
  | @heldField cx i _ _ _ _ _ _ _ _ _ _ _ _ parent _ pos =>
    have depth := pos.structDepth
    subst i
    exact ⟨_,_,_,_,_,_,_,_,_,_,(gap.parents (by omega) parent).scope (child := cx.deeper) rfl,pos⟩
  | guarded parent _ pos => exact (gap.noDirect (.mapElement parent pos rfl)).elim
  | component parent => exact (gap.component parent).elim
  | scrutinee parent => exact (gap.noDirect (.scrutinee parent)).elim
  | indexed parent => exact (gap.noDirect (.indexed parent)).elim
  | indexKey parent _ check dom => exact (gap.noDirect (.indexKey parent check dom)).elim
  | endpoint parent _ pos => exact (gap.noDirect (.endpoint parent pos)).elim
  | negated parent => exact (gap.negated parent).elim
  | minus parent _ _ nonliteral => exact (gap.minus parent nonliteral).elim
  | operand parent kind _ _ pos => exact (gap.noDirect (.operand parent kind pos)).elim
  | compared parent kind _ _ pos => exact (gap.noDirect (.compared parent kind pos)).elim
  | subset parent _ _ pos => exact (gap.noDirect (.subset parent pos)).elim
  | probe parent _ order => exact (gap.noDirect (.probe parent order)).elim
  | container parent _ order => exact (gap.noDirect (.container parent order)).elim
  | memberBound parent _ order pos => exact (gap.noDirect (.memberBound parent order pos)).elim
  | typedPrefix => contradiction
  | typedLeft parent kind _ keep atomic => exact (gap.typedLeft parent kind keep atomic).elim
  | typedRight parent kind _ keep prev => exact (gap.typedRight parent kind keep prev).elim
  | typedOrder parent kind _ infer atomic _ pos => exact (gap.typedOrder parent kind infer atomic pos).elim
  | typedSibling parent kind _ prev => exact (gap.typedSibling parent kind prev).elim
  | arithLeft parent kind chain _ left =>
    simp at actual
    cases actual
    exact (gap.arithLeft parent kind chain left).elim
  | arithRight parent kind chain _ left => exact (gap.arithRight parent kind chain left).elim
  | logicLeft parent kind _ _ left =>
    simp at actual
    cases actual
    exact (gap.logicLeft parent kind left).elim
  | logicRight parent kind _ ordinary left => exact (gap.logicRight parent kind ordinary left).elim
  | arm parent _ first _ _ _ row scope => exact (gap.noDirect (.arm parent first row scope)).elim

section RecordFields
open BodyHistory BodyHistory.Slots BodyLayout.Operand
local notation "walk" => BodyLimits.Occurrence.visit
private abbrev FieldRow := Ident × Option SExpr
variable {z : St} {args : List TypeExpr} {p : _root_.Surface.Path}
  {base : Option SExpr} {fields ls rest : List FieldRow} {name : Ident}

private def recordRowSites (m : Nat) : FieldRow → Collect
  | (_,some value) => walk m (.expr value)
  | (id,none) => do add .resolution id.span; add .expression id.span

private def spreadRows (base : Option SExpr) : List FieldRow :=
  base.toList.map fun x => (default,some x)

private theorem rowGrows {s m} (row : FieldRow) : Grows s (recordRowSites m row) := by
  obtain ⟨_,_|_⟩ := row
  · exact Grows.seq growsAdd growsAdd
  exact growsVisit

private def headerSites (p : _root_.Surface.Path) (ts : List TypeExpr) (m : Nat) : Collect := do
  add .resolution p.span
  ts.forM fun t => walk m (.ty t)

private theorem structWalk (m : Nat) :
    walk (m+1) (.expr (.mk (.struct p args fields base) sp)) = (do
      add .expression sp
      headerSites p args m
      (fields ++ spreadRows base).forM (recordRowSites m)) := by
  rw [BodyLimits.Occurrence.visit]
  dsimp only
  rw [Slots.loop (g := recordRowSites m) (by rintro ⟨i,_|e⟩ <;> simp only [recordRowSites,bind_assoc])]
  unfold headerSites
  have append : (fields ++ spreadRows base).forM (recordRowSites m) =
      (fields.forM (recordRowSites m) >>= fun _ => (spreadRows base).forM (recordRowSites m)) :=
    List.forM_append
  rw [append,bind_assoc]
  cases base <;> simp [spreadRows,recordRowSites]

/-- Use the actual field position and checker input. A record keeps
its spread last in both the occurrence walk and the checker. -/
theorem Anchored.recordChild {y t out}
    (parent : Anchored rs c (d+4) b (.mk (.struct p args fields base) sp) w)
    (body : (Check.exprBodyAt (d+2) (.mk (.struct p args fields base) sp) w).run b = .ok (v,z))
    (eq : fields ++ spreadRows base = ls ++ (name,some e) :: rest)
    (run : (Check.exprAt d e t).run a = .ok (y,out))
    (flag : a.record = b.record)
    (before : ∀ {k : Focus}, Good k args → Good k ls → State k b → State k a)
    (after : ∀ {k : Focus}, Good k rest → State k out → State k z) :
    Enclosed rs c d a e t := by
  obtain ⟨full,_,_,_,_,_,root,lift⟩ := parent
  refine ⟨⟨_,_,run⟩,_,_,_,_,root,?_⟩
  intro f post slot
  have grow (m) : Grows f.sp (headerSites p args m) :=
    Grows.seq growsAdd (growsList fun _ => growsVisit)
  have perm : (fields ++ spreadRows base).Perm ((name,some e) :: (ls ++ rest)) :=
    eq.symm ▸ List.perm_middle
  have cut := fun m => focusItem (f := recordRowSites m) perm rowGrows (slot.cost m)
  apply lift
  apply encloseEither full (sites := fun m => headerSites p args m >>= fun _ =>
      (fields ++ spreadRows base).forM (recordRowSites m))
    (by rintro (_|i) s out miss <;> cases miss <;> rfl) structWalk
    (fun m => Cost.seq (grow m) (cut m).1)
  intro m mode val endState h active room check
  rw [body] at check
  cases check
  obtain ⟨front,items⟩ := room.split (grow m) (cut m).1
  obtain ⟨here,away⟩ := (cut m).2 items
  have clean {k : Focus} (same : k.key.span = f.sp) : Good k (ls ++ rest) := by
    rintro ⟨id,value⟩ mem
    refine ⟨by cases value <;> trivial,?_⟩
    rintro x rfl
    apply child.expr (d := m)
    intro _; rw [same]; exact away _ mem
  have clear : child (focus mode f.sp) (headerSites p args m) := fun _ => front.none (grow m)
  have types := (clear.split growsAdd (growsList fun _ => growsVisit)).2
  have pre := before (fun t i => (types.each (fun _ => growsVisit) t i).ty)
    (fun x i => clean rfl x (List.mem_append_left _ i)) h
  obtain ⟨saved,snap⟩ := slot.keep pre (flag.trans active) here run
  exact ⟨after (fun x i => clean rfl x (List.mem_append_right _ i)) saved,snap⟩

theorem Anchored.spread {fs first y}
    (parent : Anchored rs c (d+4) b (.mk (.struct p args fields (some e)) sp) w)
    (body : (Check.exprBodyAt (d+2) (.mk (.struct p args fields (some e)) sp) w).run b = .ok (v,z))
    (start : (recordStart d p args fields w sp).run b = .ok (some (fs,first),a))
    (term : (Check.exprAt d e (some v.ty)).run a = .ok (y,z)) :
    Enclosed rs c d a e (some v.ty) :=
  parent.recordChild (ls := fields) (name := default) (rest := []) body rfl term
    (recordEndProgress start).record (fun types rows h => recordStartSlots start types rows h)
    (fun _ h => h)

end RecordFields

section RecordCompletion
open BodyHistory BodyHistory.Slots
variable {z : St} {args : List TypeExpr} {p : _root_.Surface.Path}
  {base : Option SExpr} {fields ls rest : List FieldRow} {name : Ident}

theorem Initializers.keep {fs} {k : Focus} (checks : Initializers d fs b fields z)
    (ok : Good k fields) (h : State k b) : State k z := by
  induction checks with
  | nil => exact h
  | cons _ checked _ ih =>
    have good := (ok _ (.head _)).2 _ rfl
    exact ih (fun _ mem => ok _ (.tail _ mem)) (((Slots.step d).exprAt _ _ good h checked).1)

theorem RowEnd.keep {t} {k : Focus} (term : RowEnd d base t a z)
    (ok : Good k (spreadRows base)) (h : State k a) : State k z := by
  cases base with
  | none =>
    change a = z at term
    exact term ▸ h
  | some x =>
    obtain ⟨_,run⟩ := term
    have good : Good k x := (ok _ (.head _)).2 _ rfl
    exact ((Slots.step d).exprAt _ _ good h run).1

theorem Anchored.initializer {fs first m f y out}
    (parent : Anchored rs c (d+4) b
      (.mk (.struct p args (ls ++ (name,some e)::rest) base) sp) w)
    (body : (Check.exprBodyAt (d+2)
      (.mk (.struct p args (ls ++ (name,some e)::rest) base) sp) w).run b = .ok (v,z))
    (start : (recordStart d p args (ls ++ (name,some e)::rest) w sp).run b = .ok (some (fs,first),a))
    (term : RowEnd d base v.ty a z) (pre : Initializers d fs first ls m)
    (run : (Check.exprAt d e (some f)).run m = .ok (y,out))
    (post : Initializers d fs out rest a) : Enclosed rs c d m e (some f) := by
  refine parent.recordChild (ls := ls) (name := name) (rest := rest ++ spreadRows base)
    body (by simp only [List.append_assoc,List.cons_append]) run
    (pre.progress.record.trans (recordStartProgress start).record) ?_ ?_
  · intro k types left h
    exact pre.keep left (recordFirstSlots start types h)
  · intro k right h
    exact term.keep (fun x i => right x (List.mem_append_right _ i))
      (post.keep (fun x i => right x (List.mem_append_left _ i)) h)

private theorem keepWritten {fs gs z} {k : Focus} (rows : BodyRecords.RowChecks d fs b gs z)
    (ok : Good k gs) (h : State k b) : State k z := by
  induction rows with
  | nil => exact h
  | cons _ checked _ ih =>
    apply ih (fun _ mem => ok _ (.tail _ mem))
    cases checked with
    | explicit run =>
      exact ((Slots.step d).exprAt _ _ ((ok _ (.head _)).2 _ rfl) h run).1
    | shorthand run _ => exact ((Slots.step d).pathExprAt (k := k) _ _ trivial h run).1

/-- The selected child can sit between shorthand fields in either a
struct row or a variant payload. Keep its input through allocation
and its output through the spread or the final constructor write. -/
theorem Anchored.written {f}
    (parent : Anchored rs c (d+4) b (.mk (.struct p args fields base) sp) w)
    (field : BodyRecords.WrittenField d b p args fields base sp w a name e f) :
    Enclosed rs c d a e (some f.ty) := by
  obtain @⟨pre,tail,first,fs,_,_,_,_,_,_,body,_,route,rfl,earlier,_,run,later⟩ := field
  refine parent.recordChild (ls := pre) (name := name) (rest := tail ++ spreadRows base)
    body (by simp only [List.append_assoc,List.cons_append]) run
    (route.before.1.trans earlier.progress).record ?_ ?_
  · intro k types left h
    apply keepWritten earlier left
    have beginRow : ∀ {u}, BodyRecords.RowStart d p args b u → State k u := by
      rintro _ (rfl | ⟨_,_,_,_,_,_,inst⟩)
      · exact h
      exact ((Slots.step d).instGenericAt _ _ _ types h inst).1
    cases route with
    | record start => exact beginRow start
    | named start ctor => exact ((Slots.step d).resolveCtorAt _ _ (beginRow start) ctor).1
  · intro k right h
    have last := keepWritten later (fun x i => right x (List.mem_append_left _ i)) h
    cases route with
    | named _ _ _ _ note => exact (Slots.Safe.noteRes (k := k) _ _ trivial last note).1
    | record _ _ finish =>
      cases finish with
      | whole => exact last
      | update check =>
        exact ((Slots.step d).exprAt _ _ ((right _ (List.mem_append_right _ (.head _))).2 _ rfl)
          last check).1

theorem StructSlot.enclosed (slot : StructSlot rs c d a e w) : Enclosed rs c d a e w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,parent,pos⟩ := slot
  cases pos with
  | written field => exact parent.written field
  | initializer body start term pre _ run post =>
    exact parent.initializer body start term pre run post
  | spread body start term => exact parent.spread body start term

/-- The first missing visit would have to be a struct argument, but
both an explicit initializer and a spread have enclosing boundaries. -/
theorem VisitPath.anchored (path : ValuePath rs c (d+2) b e w n) :
    Anchored rs c (d+2) b e w := by
  apply path.anchorOfGaps
  intro cx i start x hint fuel path gap
  exact gap.missing (gap.remaining path).enclosed.anchored

theorem visitSites (rs : BodyLimits.RequestRoots st) (c : Cx) : VisitSites rs c :=
  fun path => path.anchored.site

theorem typeHistory (selected : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.scan st = .ok ()) (c : Cx) : TypeHistory rs c :=
  VisitSites.history (visitSites rs c) selected scan

end RecordCompletion

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
