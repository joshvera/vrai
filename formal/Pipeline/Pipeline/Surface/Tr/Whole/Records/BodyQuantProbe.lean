import Pipeline.Surface.Tr.Whole.Records.BodyQuantEntries
import Pipeline.Surface.Tr.Whole.Records.BodyOperandSlots
import Pipeline.Surface.Tr.Whole.Records.BodyQuantLookup

/-! F0019, #440. Membership has three checking orders. A literal set
may use the inner probe directly. An inferred set gets the left type.
Otherwise the right operand supplies the probe type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {kt vt τ : Ty} {st before after : St} {rs : BodyLimits.RequestRoots st}

variable {l r : SExpr} {want : Option Check.Ty} {raw : V}

def literalType (l : SExpr) (v : V) : Check.M Check.Ty := do
  if Check.isBv v.ty then pure v.ty else do
    let _ ← Check.expectedV l v (some (Check.probeTy .int))
    pure Check.Ty.int

/-- Index both operand writes in source order, regardless of which one
ran first. Keep the element type and the right operand's input
state and expectation for descent into the set. -/
inductive ProbeOrder (d : Nat) (b : St) (l r : SExpr) (z : St) :
    V → St → Check.Ty → St → Option Check.Ty → V → St → Prop where
  | literal {v m a t u}
      (lit : Check.literalSet r = true)
      (left : (Check.exprInnerAt d l (some (Check.probeTy .int))).run b = .ok (v,m))
      (width : (literalType l v).run m = .ok (t,u))
      (right : (Check.exprAt d r (some (.set t))).run u = .ok (a,z)) :
      ProbeOrder d b l r z v m t u (some (.set t)) a z
  | infer {s v m a}
      (lit : Check.literalSet r ≠ true)
      (test : (Check.needsContext r).run b = .ok (true,s))
      (left : (Check.exprAt d l none).run s = .ok (v,m))
      (right : (Check.exprAt d r (some (.set v.ty))).run m = .ok (a,z)) :
      ProbeOrder d b l r z v m v.ty m (some (.set v.ty)) a z
  | known {s v m a t}
      (lit : Check.literalSet r ≠ true)
      (test : (Check.needsContext r).run b = .ok (false,s))
      (right : (Check.exprAt d r none).run s = .ok (v,m))
      (element : v.ty = .set t)
      (left : (Check.exprAt d l (some (Check.probeTy t))).run m = .ok (a,z)) :
      ProbeOrder d b l r z a z t s none v m

def ProbeRun (d : Nat) (b : St) (l r : SExpr) (z : St) : Prop :=
  ∃ x m t start expected y u, ProbeOrder d b l r z x m t start expected y u

variable {x y : V} {m u start : St} {t : Check.Ty} {expected : Option Check.Ty}

private theorem ProbeOrder.run (order : ProbeOrder d before l r after x m t start expected y u) :
    ProbeRun d before l r after := ⟨x,m,t,start,expected,y,u,order⟩

theorem literalProbe {v : V} {t : Check.Ty}
    (run : (literalType l v).run before = .ok (t,after)) :
    (Check.isBv v.ty = true ∧ t = v.ty ∧ after = before) ∨
    (Check.isBv v.ty ≠ true ∧ t = .int ∧
      ∃ a, (Check.expectedV l v (some (Check.probeTy .int))).run before = .ok (a,after)) := by
  unfold literalType at run
  split at run
  · cases run; exact .inl ⟨by assumption,rfl,rfl⟩
  · obtain ⟨v,m,checked,done⟩ := BodyHistory.bindRun run
    cases done
    exact .inr ⟨by assumption,rfl,v,checked⟩

theorem probeRun (run : (Check.binaryAt (d+1) .in_ l r want sp).run before =
    .ok (raw,after)) : raw.ty = .bool ∧ ProbeRun d before l r after := by
  rw [Check.binaryAt.eq_def] at run
  by_cases lit : Check.literalSet r = true
  · simp only [lit,↓reduceIte,pure_bind] at run
    obtain ⟨v,m,left,more⟩ := BodyHistory.bindRun run
    split at more
    · rename_i bv
      obtain ⟨a,z,right,done⟩ := BodyHistory.bindRun more
      cases done
      refine ⟨rfl,ProbeOrder.run (.literal lit left ?_ right)⟩
      rw [literalType,ite_eq_left bv] <;> rfl
    · rename_i int
      obtain ⟨_,u,expect,rest⟩ := BodyHistory.bindRun more
      obtain ⟨a,z,right,done⟩ := BodyHistory.bindRun rest
      cases done
      refine ⟨rfl,ProbeOrder.run (.literal lit left ?_ right)⟩
      rw [literalType,ite_eq_right int,StateT.run_bind,expect] <;> rfl
  · simp only [lit,pure_bind] at run
    obtain ⟨test,s,probe,more⟩ := BodyHistory.bindRun run
    cases test with
    | true =>
      simp only [↓reduceIte] at more
      obtain ⟨v,m,left,rest⟩ := BodyHistory.bindRun more
      obtain ⟨a,z,right,done⟩ := BodyHistory.bindRun rest
      cases done
      exact ⟨rfl,ProbeOrder.run (.infer lit probe left right)⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at more
      obtain ⟨v,m,right,rest⟩ := BodyHistory.bindRun more
      split at rest
      · rename_i t elem
        try simp only [bind_assoc,pure_bind] at rest
        obtain ⟨a,z,left,done⟩ := BodyHistory.bindRun rest
        cases done
        exact ⟨rfl,ProbeOrder.run (.known lit probe right elem left)⟩
      · obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun rest
        first | contradiction | (obtain ⟨_,_,bad,_⟩ := BodyHistory.bindRun bad; contradiction)

section Coercion
variable {plain : Span → Prop}

/-- A full check of a literal tree or fixed-width literal preserves
both tables, including at a guard scrutinee with no expectation. -/
theorem checkedProbeTables {w : Option Check.Ty}
    (lhs : LiteralTree plain l ∨ ∃ text pos, l = .mk (.bitVec text) pos)
    (run : (Check.exprAt d l w).run before = .ok (x,after)) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  rcases lhs with tree | ⟨text,pos,rfl⟩
  · exact tree.tables run
  obtain ⟨j,raw,a,_,visit⟩ := BodyExpr.traceExpr run
  have body := visit.body
  cases j with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ j =>
    obtain ⟨sign,width,ty⟩ := BodyExpr.bitRun body
    have same : a = before := by
      rw [Check.exprBodyAt.eq_def] at body
      simp only [_root_.Surface.Expr.k] at body
      split at body <;> cases body <;> rfl
    subst a
    apply destinationTables visit
    intro target _
    left
    rw [ty]
    cases target <;> try rfl
    rw [Check.needsCoerce.eq_def]
    split <;> rfl

/-- The width test may skip the expected-value check of the probe.
In that branch use only the intrinsic visit. In the other two orders
the set's context test is read-only, whichever operand goes first. -/
theorem ProbeOrder.tables
    (order : ProbeOrder d before l r after x m t start expected y u)
    (lhs : LiteralTree plain l ∨ ∃ text pos, l = .mk (.bitVec text) pos)
    (rhs : LiteralTree plain r) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  cases order with
  | literal _ left width right =>
    obtain ⟨one,two⟩ := rhs.tables right
    rw [one,two]
    rcases literalProbe width with ⟨_,_,eq⟩ | ⟨_,_,v,meet⟩
    · rw [eq]
      exact intrinsicProbeTables lhs left
    · have full : (Check.exprAt (d+1) l (some (Check.probeTy .int))).run before =
          .ok (v,start) := by
        rw [Check.exprAt,StateT.run_bind,left,BodyHistory.okBind]
        exact meet
      exact checkedProbeTables lhs full
  | infer _ test left right =>
    cases rhs.probe (d := checkDepth) test
    obtain ⟨one,two⟩ := rhs.tables right
    rw [one,two]
    exact checkedProbeTables lhs left
  | known _ test right _ left =>
    cases rhs.probe (d := checkDepth) test
    obtain ⟨one,two⟩ := checkedProbeTables lhs left
    rw [one,two]
    exact rhs.tables right

/-- Include the membership node's own recording and Boolean result. -/
theorem membershipTables {v : V} {z : St}
    (visit : BodyExpr.Trace (d+2) before (.mk (.binary .in_ l r) sp) want raw after v z)
    (lhs : LiteralTree plain l ∨ ∃ text pos, l = .mk (.bitVec text) pos)
    (rhs : LiteralTree plain r) :
    z.wantAt = before.wantAt ∧ z.monoWant = before.monoWant := by
  have body := visit.body
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  obtain ⟨ty,_,_,_,_,_,_,_,order⟩ :=
    probeRun (d := d) (l := l) (r := r) (sp := sp) (want := want) body
  have neutral : NoDestination raw want := by
    intro target _
    left
    rw [ty]
    cases target <;> rfl
  obtain ⟨one,two⟩ := destinationTables visit neutral
  rw [one,two]
  exact order.tables lhs rhs

end Coercion

theorem ProbeOrder.right (order : ProbeOrder d before l r after x m t start expected y u) :
    (Check.exprAt d r expected).run start = .ok (y,u) := by
  cases order <;> assumption

private theorem recorded {e : SExpr} {w : Option Check.Ty}
    (run : (Check.exprAt d e w).run before = .ok (x,m))
    (active : before.record = true) (keep : BodyStmt.TypeWrite.Survives cx m e.sp) :
    ∃ a, cx.tyAtRec cx.unit e.sp = some a ∧
      Front.lay cx.st Front.layDepth a = Front.lay cx.st Front.layDepth x.ty := by
  obtain ⟨a,hit,ok,_⟩ := BodyStmt.TypeWrite.agreement run active keep
  exact ⟨a,hit,BodyExpr.compatibleLayout ok⟩

private theorem contextRecord {test : Bool}
    (run : (Check.needsContext r).run before = .ok (test,u))
    (active : before.record = true) : u.record = true :=
  ((BodyHistory.Pass.Safe.needsContext r).run (b := true) run).record.trans active

private theorem exprRecord {e : SExpr} {w : Option Check.Ty}
    (run : (Check.exprAt d e w).run before = .ok (x,m))
    (active : before.record = true) : m.record = true :=
  (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) run).record.trans active

/-- The right operand starts after the context test, the left
check or its literal-width adjustment, depending on the order. -/
theorem ProbeOrder.rightRecord (order : ProbeOrder d before l r after x m t start expected y u)
    (record : before.record = true) : start.record = true := by
  cases order with
  | literal _ left width _ =>
    have first := (((BodyHistory.Pass.step d).exprInnerAt _ _).run
      (b := true) left).record.trans record
    rcases literalProbe width with ⟨_,_,eq⟩ | ⟨_,_,_,meet⟩
    · rw [eq]; exact first
    · exact ((BodyHistory.Pass.Safe.expectedV _ _ _).run (b := true) meet).record.trans first
  | infer _ test left _ => exact exprRecord left (contextRecord test record)
  | known _ test _ _ _ => exact contextRecord test record

section Recording
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyLayout (InsideValue)
open BodyLayout.Operand (Pair Proper)
local notation "walk" => BodyLimits.Occurrence.visit

private theorem afterExpr {e : SExpr} {w : Option Check.Ty}
    (run : (Check.exprAt d e w).run before = .ok (x,m)) : Pass.During before m :=
  (((Pass.step d).exprAt _ _).progress (b := true) run).during

/-- Follow the left operand's actual interval. The domain may run
before or after it, but the occurrence walk stays in source order. -/
private theorem leftThrough {a z post : St} {e : SExpr}
    (site : InsideValue a z l e post) (suffix : Pass.During z after)
    (pre : ∀ {q : Focus}, Good q r → State q before → State q a)
    (flag : before.record = true → a.record = true)
    (later : ∀ {q : Focus}, Good q r → State q z → State q after) :
    InsideValue before after (.mk (.binary .in_ l r) sp) e post ∧
      Proper (.mk (.binary .in_ l r) sp) e := by
  have pair : Pair l r (.mk (.binary .in_ l r) sp) := .binary
  have cost : ∀ n, Cost e.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
    fun n => Cost.seq (site.cost n) growsVisit
  obtain ⟨whole,proper⟩ := pair.enclose (x := e) cost
  refine ⟨⟨site.later.trans suffix,whole,?_⟩,proper⟩
  intro mode n k h active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [pair.walks] at room
    obtain ⟨focus,away⟩ := (room.split growsAdd (cost n)).2.split (site.cost n) growsVisit
    have good : ∀ {q : Focus}, q.key.span = e.sp → Good q r :=
      fun eq => child.expr (d := n) fun _ => by rw [eq]; exact away.none growsVisit
    obtain ⟨held,snap⟩ := site.protect (pre (good rfl) h) (flag active) focus
    exact ⟨later (good rfl) held,snap⟩

private theorem ProbeOrder.leftInside
    (order : ProbeOrder d before l r after x m t start expected y u) :
    InsideValue before after (.mk (.binary .in_ l r) sp) l m ∧
      Proper (.mk (.binary .in_ l r) sp) l := by
  cases order with
  | literal _ left width right =>
    refine leftThrough (.intrinsic left) (.trans ?_ (afterExpr right)) (fun _ => id) id ?_
    · rcases literalProbe width with ⟨_,_,rfl⟩ | ⟨_,_,_,meet⟩
      · exact .refl _
      · exact ((Pass.Safe.expectedV _ _ _).progress (b := true) meet).during
    intro q good held
    refine ((Slots.step d).exprAt _ _ good ?_ right).1
    rcases literalProbe width with ⟨_,_,rfl⟩ | ⟨_,_,_,meet⟩
    · exact held
    · exact (Slots.Safe.expectedInt _ _ held meet).1
  | infer _ test left right =>
    exact leftThrough (.here left) (afterExpr right) (fun _ h => (Slots.Safe.needsContext _ h test).1)
      (contextRecord test) (fun good h => ((Slots.step d).exprAt _ _ good h right).1)
  | known _ test right _ left =>
    exact leftThrough (.here left) (.refl _) (fun good h => ((Slots.step d).exprAt _ _ good
      (Slots.Safe.needsContext _ h test).1 right).1)
      (fun h => exprRecord right (contextRecord test h)) (fun _ => id)

/-- Retain an arbitrary descendant of the domain. This includes an
element visited before the set loop to establish the element type. -/
private theorem ProbeOrder.rightInside {e : SExpr} {post : St}
    (order : ProbeOrder d before l r after x m t start expected y u)
    (site : InsideValue start u r e post) :
    InsideValue before after (.mk (.binary .in_ l r) sp) e post ∧
      Proper (.mk (.binary .in_ l r) sp) e := by
  have pair : Pair l r (.mk (.binary .in_ l r) sp) := .binary
  have cost : ∀ n, Cost e.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
    fun n => Cost.seq growsVisit (site.cost n)
  obtain ⟨whole,proper⟩ := pair.enclose (x := e) cost
  refine ⟨⟨site.later.trans ?_,whole,?_⟩,proper⟩
  · cases order with
    | literal | infer => exact .refl _
    | known _ _ _ _ left => exact afterExpr left
  intro mode n k h active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [pair.walks] at room
    obtain ⟨away,focus⟩ := (room.split growsAdd (cost n)).2.split growsVisit (site.cost n)
    have good : ∀ {q : Focus}, q.key.span = e.sp → Good q l :=
      fun eq => child.expr (d := n) fun _ => by rw [eq]; exact away.none growsVisit
    have flag := order.rightRecord active
    cases order with
    | literal _ left width _ =>
      have pre := ((Slots.step d).exprInnerAt _ _ (good rfl) h left).1
      apply site.protect _ flag focus
      rcases literalProbe width with ⟨_,_,rfl⟩ | ⟨_,_,_,meet⟩
      · exact pre
      · exact (Slots.Safe.expectedInt _ _ pre meet).1
    | infer _ test left _ =>
      have pre := (Slots.Safe.needsContext _ h test).1
      exact site.protect ((Slots.step d).exprAt _ _ (good rfl) pre left).1 flag focus
    | known _ test _ _ left =>
      have pre := (Slots.Safe.needsContext _ h test).1
      obtain ⟨held,snap⟩ := site.protect pre flag focus
      exact ⟨((Slots.step d).exprAt _ _ (good rfl) held left).1,snap⟩

/-- Recover both operands at their own post-states from one protected
membership check. The domain supplies its nested writes as well. -/
theorem ProbeOrder.writes {v : V} {z : St}
    (order : ProbeOrder d before l r after x m t start expected y u)
    (visit : BodyExpr.Trace (d+2) before (.mk (.binary .in_ l r) sp) want raw after v z)
    (keep : WritesInside cx before z (.mk (.binary .in_ l r) sp)) :
    BodyStmt.TypeWrite.Survives cx m l.sp ∧ WritesInside cx start u r := by
  obtain ⟨_,_,_,run⟩ := visit.continuation
  obtain ⟨lhs,proper⟩ := order.leftInside (sp := sp)
  refine ⟨keep (BodyLayout.Operand.wrap ⟨_,.inl run⟩ visit.body lhs proper),?_⟩
  intro e post child
  obtain ⟨rhs,proper⟩ := order.rightInside (sp := sp) child
  exact keep (BodyLayout.Operand.wrap ⟨_,.inl run⟩ visit.body rhs proper)

/-- With the literal-set probe expectation, a plain integer does
not acquire a width. Explicitly suffixed literals are outside this
tree and can stop at the intrinsic call. -/
private theorem LiteralTree.noIntrinsicWidth {plain : Span → Prop}
    (tree : LiteralTree plain l)
    (left : (Check.exprInnerAt d l (some (Check.probeTy .int))).run before = .ok (x,m)) :
    Check.isBv x.ty ≠ true := by
  cases d with
  | zero => rw [Check.exprInnerAt] at left; contradiction
  | succ d =>
    obtain ⟨_,body⟩ := BodyExpr.innerRun left
    cases d with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      cases tree with
      | atom leaf _ =>
        cases leaf with
        | boolean =>
          rw [Check.exprBodyAt.eq_def] at body
          simp only [_root_.Surface.Expr.k] at body
          cases body
          exact Bool.false_ne_true
        | integer =>
          rcases BodyExpr.intRun body with kind | ⟨s,w,kind,target⟩
          · rw [kind]; exact Bool.false_ne_true
          · rw [kind] at target; cases target
      | @set xs pos _ _ =>
        by_cases empty : xs = []
        · subst xs
          rw [Check.exprBodyAt.eq_def] at body
          simp only [_root_.Surface.Expr.k,List.isEmpty_nil,↓reduceIte,Check.probeTy] at body
          cases body
          exact Bool.false_ne_true
        obtain ⟨_,_,_,kind⟩ := nonemptySetRun empty body
        rw [kind]; exact Bool.false_ne_true
      | map =>
        obtain ⟨_,_,_,kind,_⟩ := mapPairsRun body
        rw [kind]; exact Bool.false_ne_true

/-- Recover the checked probe interval and its embedding in the parent.
A literal probe has a full interval only after its expected-value check.
The bit-vector shortcut is excluded by the literal tree. -/
private theorem ProbeOrder.literalVisit {v : V} {z : St} {p : Span → Prop}
    (order : ProbeOrder d before l r after x m t start expected y u)
    (visit : BodyExpr.Trace (d+2) before (.mk (.binary .in_ l r) sp) want raw after v z)
    (tree : LiteralTree p l) :
    ∃ i a target val out, (Check.exprAt i l target).run a = .ok (val,out) ∧
      (∀ st n, Front.lay st n val.ty = Front.lay st n x.ty) ∧
      (before.record = true → a.record = true) ∧
      ∀ {e post}, InsideValue a out l e post →
        InsideValue before z (.mk (.binary .in_ l r) sp) e post := by
  obtain ⟨_,_,_,run⟩ := visit.continuation
  have lift {a out : St}
      (suffix : Pass.During out after)
      (pre : ∀ {q : Focus}, Good q r → State q before → State q a)
      (flag : before.record = true → a.record = true)
      (later : ∀ {q : Focus}, Good q r → State q out → State q after) :
      ∀ {e post}, InsideValue a out l e post →
        InsideValue before z (.mk (.binary .in_ l r) sp) e post := by
    intro e post site
    obtain ⟨inside,proper⟩ := leftThrough (sp := sp) site suffix pre flag later
    exact BodyLayout.Operand.wrap ⟨_,.inl run⟩ visit.body inside proper
  cases order with
  | literal _ left width right =>
    rcases literalProbe width with ⟨bits,_,_⟩ | ⟨_,_,value,meet⟩
    · exact False.elim (tree.noIntrinsicWidth left bits)
    have full : (Check.exprAt (d+1) l (some (Check.probeTy .int))).run before =
        .ok (value,start) := by
      rw [Check.exprAt,StateT.run_bind,left,BodyHistory.okBind]
      exact meet
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr full
    exact ⟨_,_,_,_,_,full,fun _ _ => trace.expectedLayout.trans
      (BodyExpr.compatibleLayout ((BodyExpr.expectedResult meet).1 _ rfl)).symm,
      id,lift (afterExpr right) (fun _ => id) id
        (fun good h => ((Slots.step d).exprAt _ _ good h right).1)⟩
  | infer _ test left right =>
    exact ⟨_,_,_,_,_,left,fun _ _ => rfl,contextRecord test,
      lift (afterExpr right) (fun _ h => (Slots.Safe.needsContext _ h test).1)
        (contextRecord test) (fun good h => ((Slots.step d).exprAt _ _ good h right).1)⟩
  | known _ test right _ left =>
    have flag := fun h => exprRecord right (contextRecord test h)
    exact ⟨_,_,_,_,_,left,fun _ _ => rfl,flag,
      lift (.refl _) (fun good h => ((Slots.step d).exprAt _ _ good
        (Slots.Safe.needsContext _ h test).1 right).1) flag (fun _ => id)⟩

/-- An observation of reached descendants suffices for both operand
trees, regardless of which side was checked first. -/
theorem ProbeOrder.observe {v : V} {z : St} {p q : Span → Prop}
    (order : ProbeOrder d before l r after x m t start expected y u)
    (visit : BodyExpr.Trace (d+2) before (.mk (.binary .in_ l r) sp) want raw after v z)
    (lhs : LiteralTree p l) (rhs : LiteralTree p r)
    (read : ∀ {e post}, InsideValue before z (.mk (.binary .in_ l r) sp) e post → p e.sp → q e.sp) :
    LiteralTree q l ∧ LiteralTree q r := by
  obtain ⟨_,_,_,_,_,left,_,_,lift⟩ := order.literalVisit visit lhs
  refine ⟨lhs.observe left fun child => read (lift child),rhs.observe order.right ?_⟩
  intro e post child
  obtain ⟨_,_,_,run⟩ := visit.continuation
  obtain ⟨inside,proper⟩ := order.rightInside (sp := sp) child
  exact read (BodyLayout.Operand.wrap ⟨_,.inl run⟩ visit.body inside proper)

/-- Translate a plain probe under the actual input state and
expectation. In the literal-set branch use a full visit only after
recovering the checker's expected-value call. -/
theorem ProbeOrder.literalArgument {v : V} {z : St} {j : Nat}
    (order : ProbeOrder d before l r after x m t start expected y u)
    (visit : BodyExpr.Trace (d+2) before (.mk (.binary .in_ l r) sp) want raw after v z)
    (active : before.record = true)
    (keep : WritesInside cx before z (.mk (.binary .in_ l r) sp))
    (tree : LiteralTree (fun pos => cx.wantAtRec cx.unit pos = none) l)
    (layout : Front.lay cx.st Front.layDepth x.ty = some τ)
    (scan : BodyLimits.AtTypeScan j cx k l) :
    ∃ a, trAt k Φ Γ cx τ l = .ok a := by
  obtain ⟨i,a,target,val,out,left,ty,flag,lift⟩ := order.literalVisit visit tree
  have op : LiteralOperand i j k cx a l target val out τ :=
    ⟨left,flag active,(ty _ _).trans layout,scan⟩
  exact op.atCaller rfl (tree.input op rfl fun site => keep (lift site))

end Recording

/-- With a known set the right operand is read before the probe. In
the two remaining orders it is checked under the element expectation. -/
theorem ProbeOrder.domain (order : ProbeOrder d before l r after x m t start expected y u)
    (record : before.record = true) (keep : BodyStmt.TypeWrite.Survives cx u r.sp) :
    (∃ a, cx.tyAtRec cx.unit r.sp = some a ∧
      Front.lay cx.st Front.layDepth a = Front.lay cx.st Front.layDepth y.ty) ∧
    Front.lay cx.st Front.layDepth y.ty = Front.lay cx.st Front.layDepth (.set t) := by
  refine ⟨recorded order.right (order.rightRecord record) keep,?_⟩
  cases order with
  | literal _ _ _ right | infer _ _ _ right =>
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr right
    exact trace.expectedLayout
  | known _ _ _ ty _ => rw [ty]

/-- A literal set uses the inner probe write. In particular a fixed-width
probe in this order need never pass an integer expectation. -/
theorem ProbeOrder.probe (order : ProbeOrder d before l r after x m t start expected y u)
    (record : before.record = true) :
    (BodyStmt.TypeWrite.Survives cx m l.sp → ∃ a, cx.tyAtRec cx.unit l.sp = some a ∧
      Front.lay cx.st Front.layDepth a = Front.lay cx.st Front.layDepth x.ty) ∧
    ∀ σ, Front.lay cx.st Front.layDepth t = some σ →
      Front.lay cx.st Front.layDepth x.ty = some σ := by
  cases order with
  | literal _ left width _ =>
    constructor
    · intro keep
      cases d with
      | zero => rw [Check.exprInnerAt.eq_1] at left; contradiction
      | succ i =>
        obtain ⟨_,body⟩ := BodyExpr.innerRun left
        have start := (((BodyHistory.Pass.step (i+1)).exprInnerAt _ _).run
          (b := true) left).record.trans record
        exact ⟨_,keep.2.trans (BodyStmt.TypeWrite.inner body left _ start keep.1),rfl⟩
    · intro σ layout
      rcases literalProbe width with ⟨_,rfl,_⟩ | ⟨_,rfl,_,meet⟩
      · exact layout
      · exact (BodyExpr.compatibleLayout ((BodyExpr.expectedResult meet).1 _ rfl)).trans layout
  | infer _ test left _ =>
    exact ⟨recorded left (contextRecord test record),fun _ => id⟩
  | known _ test right _ left =>
    exact ⟨recorded left (exprRecord right (contextRecord test record)),fun _ => probeLayout left⟩

/-- Even when the scanner skips the outer set translation, it checks
the set's own site before visiting the individual elements. -/
theorem bitSetLayout {j} {a : Check.Ty} (scan : BitSetScan j cx k r)
    (read : cx.tyAtRec cx.unit r.sp = some a) :
    ∃ τ, Front.lay cx.st Front.layDepth a = some τ := by
  unfold BitSetScan at scan
  split at scan
  · exact BodyExpr.siteLayout scan.1 read
  · unfold BodyLimits.AtTypeScan at scan
    obtain ⟨_,_,visit⟩ := BodyLimits.splitRun scan
    split at visit
    · exact BodyExpr.siteLayout (BodyLimits.splitRun visit).choose_spec.1 read
    · exact BodyExpr.siteLayout (BodyLimits.splitRun visit).choose_spec.1 read
    · exact scannedLayout (j := j) (k := k-1) visit read

/-- The domain scan supplies the set layout for every probe,
including a left-driven or literal set whose checker result is coerced. -/
theorem ProbeOrder.layouts {j : Nat} (order : ProbeOrder d before l r after x m t start expected y u)
    (record : before.record = true) (keep : BodyStmt.TypeWrite.Survives cx u r.sp)
    (scan : BodyLimits.Scanned j cx k (.value r) ∨ BitSetScan j cx k r) :
    ∃ σ, Front.lay cx.st Front.layDepth x.ty = some σ ∧
      Front.lay cx.st Front.layDepth y.ty = some (.set σ) := by
  obtain ⟨⟨_,hit,read⟩,domain⟩ := order.domain record keep
  obtain ⟨τ,layout⟩ := scan.elim (fun scan => scannedLayout scan hit)
    (fun scan => bitSetLayout scan hit)
  rw [read,domain] at layout
  obtain ⟨σ,rfl,element⟩ := setLayout layout
  exact ⟨σ,(order.probe (cx := cx) record).2 σ element,domain.trans layout⟩

/-- The recorded set layout cannot select a width. The first width
therefore comes from the probe, including in the literal-first order. -/
theorem ProbeOrder.bits {j s w} (order : ProbeOrder d before l r after x m t start expected y u)
    (record : before.record = true)
    (domain : BodyStmt.TypeWrite.Survives cx u r.sp)
    (probe : BodyStmt.TypeWrite.Survives cx m l.sp)
    (scan : BitSetScan j cx k r) (bits : (bvAt cx l.sp <|> bvAt cx r.sp) = some (s,w)) :
    Front.lay cx.st Front.layDepth x.ty = some (.bv s w) ∧
    Front.lay cx.st Front.layDepth y.ty = some (.set (.bv s w)) := by
  obtain ⟨σ,lhs,rhs⟩ := order.layouts record domain (.inr scan)
  obtain ⟨_,left,lp⟩ := (order.probe record).1 probe
  obtain ⟨_,right,rp⟩ := (order.domain record domain).1
  simp only [bvAt,left,right,Bind.bind,Option.bind,lp,rp,lhs,rhs] at bits
  cases σ <;> try contradiction
  change some (_,_) = some (s,w) at bits
  cases bits
  exact ⟨lhs,rhs⟩

def PlainProbe (k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (l r : SExpr) : Prop :=
  match r with
  | .mk (.range lo hi _) _ =>
    (∃ a, trAt k Φ Γ cx .int l = .ok a) ∧
    (∃ b, trAt k Φ Γ cx .int lo = .ok b) ∧
    (∃ c, trAt k Φ Γ cx .int hi = .ok c)
  | _ => ∃ σ, (∃ a, trAt k Φ Γ cx σ l = .ok a) ∧
      (∃ b, tr k Φ Γ cx r = .ok ⟨.set σ,b⟩)

/-- Only the actual operands are recursive premises. The bit-width
observation chooses the translator branch independently of check order. -/
def ProbeTerms (k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (l r : SExpr) : Prop :=
  match bvAt cx l.sp <|> bvAt cx r.sp with
  | some (s,w) =>
    (∃ u, trAt k Φ Γ cx (.bv s w) l = .ok u) ∧
    (∃ v, trAt k Φ Γ cx (.set (.bv s w)) r = .ok v)
  | none => PlainProbe k Φ Γ cx l r

theorem membership {v : V} {z : St}
    (here : BodyExpr.ExprReached rs (d+2) before (.mk (.binary .in_ l r) sp)
      want raw after v z (k+2) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (children : ProbeRun d before l r after → ProbeTerms k Φ Γ cx l r) :
    BodyExpr.Ready (k+2) Φ Γ cx (.mk (.binary .in_ l r) sp) τ := by
  have check := here.body
  rw [Check.exprBodyAt.eq_def] at check
  simp only [_root_.Surface.Expr.k] at check
  obtain ⟨bool,run⟩ := probeRun (d := d) (l := l) (r := r) (sp := sp) (want := want) check
  have layout := here.toTrace.intrinsicLayout.trans here.layout
  rw [bool] at layout
  change some Ty.bool = some τ at layout
  cases layout
  have terms := children run
  unfold ProbeTerms at terms
  cases bits : (bvAt cx l.sp <|> bvAt cx r.sp) with
  | some pair =>
    obtain ⟨s,w⟩ := pair
    rw [bits] at terms
    exact bitMembership plain bits terms.1 terms.2
  | none =>
    rw [bits] at terms
    change PlainProbe k Φ Γ cx l r at terms
    by_cases range : ∃ lo hi inc pos, r = .mk (.range lo hi inc) pos
    · obtain ⟨lo,hi,inc,pos,rfl⟩ := range
      exact rangeMembership plain bits terms.1 terms.2.1 terms.2.2
    · unfold PlainProbe at terms
      split at terms
      · exact False.elim (range ⟨_,_,_,_,rfl⟩)
      · obtain ⟨σ,probe,domain⟩ := terms
        exact setMembership plain bits range probe domain

/-- The scanner inspects both recorded layouts. The translator chooses
the first bit width, if one was found. -/
theorem probeBits_eq (cx : Cx) (l r : SExpr) :
    probeBits cx l r = (bvAt cx l.sp <|> bvAt cx r.sp).isSome := by
  have flag (e : SExpr) :
      ((BodyLimits.typed cx e.sp >>= Front.lay cx.st Front.layDepth) matches some (.bv ..)) =
        (bvAt cx e.sp).isSome := by
    unfold bvAt BodyLimits.typed
    cases cx.tyAtRec cx.unit e.sp >>= Front.lay cx.st Front.layDepth with
    | none => rfl
    | some t => cases t <;> rfl
  simp only [probeBits,List.any_cons,List.any_nil,Bool.or_false]
  refine (congr (congrArg Bool.or (flag l)) (flag r)).trans ?_
  cases bvAt cx l.sp <;> rfl

private theorem untypedBits {x : SExpr} {s w} (hit : Check.untypedLiteral x = true) :
    BodyExpr.BVLiteral (.bv s w) x := by
  rw [Check.untypedLiteral.eq_def] at hit
  split at hit
  · exact .pos
  · exact .neg
  · contradiction

/-- A nonempty set under a bit-vector expectation bypasses the outer
set translation. Each element still needs a checked term, including
the width check for an unsuffixed integer. -/
def BitChildren (j k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (t : Ty) (r : SExpr) : Prop :=
  match r.k with
  | .set (x::xs) => ∀ i e, (x::xs)[i]? = some e →
      BodyLimits.AtTypeScan j cx (k-2-i) e → ∃ a, trAt (k-2-i) Φ Γ cx t e = .ok a
  | _ => BodyLimits.AtTypeScan j cx k r → ∃ a, trAt k Φ Γ cx (.set t) r = .ok a

theorem bitSetTerm {j s w}
    (scan : BitSetScan j cx k r)
    (children : BitChildren j k Φ Γ cx (.bv s w) r) :
    ∃ a, trAt k Φ Γ cx (.set (.bv s w)) r = .ok a := by
  obtain ⟨kind,pos⟩ := r
  cases kind <;> try exact children scan
  case set xs =>
    cases xs with
    | nil => exact children scan
    | cons x xs =>
      obtain ⟨_,room,each⟩ := scan
      cases k with
      | zero => contradiction
      | succ k =>
        have enough : (x::xs).length < k := room
        have items : Elements k Φ Γ cx (.bv s w) (x::xs) := by
          intro i e hit
          exact children i e hit (each i e hit)
        obtain ⟨ts,run,_⟩ := elements enough items
        simp [trAt.eq_def,run,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

theorem literalChildren {j s w} (lit : Check.literalSet r = true)
    (read : ∀ xs, r.k = .set xs → ∀ e ∈ xs, BodyExpr.NumericRead cx e.sp (.bv s w)) :
    BitChildren j k Φ Γ cx (.bv s w) r := by
  rw [Check.literalSet.eq_def] at lit
  split at lit
  · rename_i xs pos
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have all : (x::xs).all Check.untypedLiteral = true := (Bool.and_eq_true _ _).mp lit |>.2
      intro i e hit scan
      have mem := List.mem_of_getElem? hit
      apply probeArgument scan (fun _ => read _ rfl e mem)
      exact fun other => False.elim (other (untypedBits (List.all_eq_true.mp all e mem)))
  · contradiction

/-- When the bit-set shortcut fires, descend at the right operand's
actual checker state. The element loop has its own depth and budget. -/
def BitInputs (d j k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (τ : Ty)
    (start : St) (expected : Option Check.Ty) (r : SExpr) (y : V) (u : St)
    (pending : Prop := True) : Prop :=
  match r.k with
  | .set (a::xs) => ∀ i raw z, d = i+4 → BodyExpr.Trace (i+2) start r expected raw z y u →
      SetChildren cx.st i j (k-1) Φ Γ cx start z (a::xs) expected raw pending
  | _ => BodyLimits.AtTypeScan j cx k r → ∃ b, trAt k Φ Γ cx (.set τ) r = .ok b

/-- A nonempty bit set needs its element translations at the
scanner's list budget. Other domain shapes use the full argument. -/
theorem LiteralTree.bitInputs {j : Nat}
    (tree : LiteralTree (fun pos => cx.wantAtRec cx.unit pos = none) r)
    (right : (Check.exprAt d r expected).run start = .ok (y,u))
    (record : start.record = true)
    (layout : Front.lay cx.st Front.layDepth y.ty = some (.set τ))
    (keep : WritesInside cx start u r) :
    BitInputs d j k Φ Γ cx τ start expected r y u := by
  have regular : BodyLimits.AtTypeScan j cx k r → ∃ b, trAt k Φ Γ cx (.set τ) r = .ok b := by
    intro scan
    have op : LiteralOperand d j k cx start r expected y u (.set τ) :=
      ⟨right,record,layout,scan⟩
    exact op.argument (.inl rfl) (by intro lit; cases lit) (tree.input op rfl keep)
  obtain ⟨kind,pos⟩ := r
  cases kind <;> try exact regular
  case set xs =>
    cases xs with
    | nil => exact regular
    | cons a xs =>
      intro i raw mid _ visit
      exact tree.setInputs visit keep

theorem checkedBitChildren {j : Nat}
    (active : start.record = true)
    (right : (Check.exprAt d r expected).run start = .ok (y,u))
    (layout : Front.lay cx.st Front.layDepth y.ty = some (.set τ))
    (scan : BitSetScan j cx k r)
    (children : BitInputs d j k Φ Γ cx τ start expected r y u) :
    BitChildren j k Φ Γ cx τ r := by
  obtain ⟨kind,pos⟩ := r
  cases kind <;> try exact children
  case set xs =>
    cases xs with
    | nil => exact children
    | cons a xs =>
      obtain ⟨i,raw,z,depth,trace⟩ := BodyExpr.traceExpr right
      cases i with
      | zero =>
        have bad := trace.body
        rw [Check.exprBodyAt.eq_1] at bad
        contradiction
      | succ i =>
        obtain ⟨vs,t,run,shape⟩ := nonemptySetRun (by simp) trace.body
        have typed := trace.intrinsicLayout.trans layout
        rw [shape] at typed
        obtain ⟨σ,eq,lay⟩ := setLayout typed
        cases eq
        cases i with
        | zero => rw [Check.sameTypeAt] at run; contradiction
        | succ i =>
          obtain ⟨_,_,each⟩ := scan
          have terms := setElementTerms active rfl run shape lay (n := k-1) each
            (children i raw z depth trace)
          exact fun h e hit _ => terms h e hit

/-- A range supplies the probe type. The two endpoint checks run inside
the right operand, before its recording and the left operand check. -/
structure RangeVisit (d : Nat) (before after : St) (l lo hi : SExpr)
    (inc : Bool) (pos : Span) where
  i : Nat
  depth : d = i+3
  domain : V
  mid : St
  right : (Check.exprAt d (.mk (.range lo hi inc) pos) none).run before = .ok (domain,mid)
  element : domain.ty = .set .int
  a : V
  u : St
  b : V
  z : St
  lower : (Check.exprAt i lo (some .int)).run before = .ok (a,u)
  upper : (Check.exprAt i hi (some .int)).run u = .ok (b,z)
  probe : V
  left : (Check.exprAt d l (some .int)).run mid = .ok (probe,after)

variable {lo hi : SExpr} {inc : Bool} {pos : Span}

theorem rangeVisit (run : ProbeRun d before l (.mk (.range lo hi inc) pos) after) :
    Nonempty (RangeVisit d before after l lo hi inc pos) := by
  have test : (Check.needsContext (.mk (.range lo hi inc) pos)).run before =
      .ok (false,before) := rfl
  obtain ⟨a,_,t,_,_,v,mid,order⟩ := run
  cases order with
  | literal lit => contradiction
  | infer _ check => rw [test] at check; cases check
  | known _ check right element left =>
    rw [test] at check
    cases check
    obtain ⟨i,raw,z,depth,trace⟩ := BodyExpr.traceExpr right
    cases i with
    | zero =>
      have bad := trace.body
      rw [Check.exprBodyAt.eq_1] at bad
      contradiction
    | succ i =>
      obtain ⟨ty,x,u,y,lower,upper⟩ := BodyExpr.intervalRun trace.body
      have shape : v.ty = .set .int := by rw [trace.resultEq]; exact ty
      rw [shape] at element
      cases element
      exact ⟨⟨i,depth,v,mid,right,shape,x,u,y,z,lower,upper,a,left⟩⟩

/-- A checked range always runs first, before the integer probe. -/
theorem RangeVisit.order (range : RangeVisit d before after l lo hi inc pos) :
    ProbeOrder d before l (.mk (.range lo hi inc) pos) after
      range.probe after .int before none range.domain range.mid :=
  .known (by intro h; contradiction) rfl range.right range.element range.left

theorem RangeVisit.writes {v : V} {z : St}
    (range : RangeVisit d before after l lo hi inc pos)
    (visit : BodyExpr.Trace (d+2) before
      (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) sp) want raw after v z)
    (keep : WritesInside cx before z (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) sp)) :
    BodyStmt.TypeWrite.Survives cx after l.sp ∧
      WritesInside cx before range.mid (.mk (.range lo hi inc) pos) :=
  range.order.writes visit keep

/-- The range's own check and the following probe preserve both
endpoint slots, including any writes beneath the endpoints. -/
theorem RangeVisit.endpoints
    (range : RangeVisit d before after l lo hi inc pos)
    (keep : WritesInside cx before range.mid (.mk (.range lo hi inc) pos)) :
    WritesInside cx before range.u lo ∧ WritesInside cx range.u range.z hi := by
  have pair : BodyLayout.Operand.Pair lo hi (.mk (.range lo hi inc) pos) := .range
  obtain ⟨i,_,_,depth,trace⟩ := BodyExpr.traceExpr range.right
  have eq : i = range.i+1 := by have := range.depth; omega
  subst i
  obtain ⟨_,_,_,run⟩ := trace.continuation
  obtain ⟨_,x,a,y,first,last⟩ := BodyExpr.intervalRun trace.body
  rw [range.lower] at first
  cases first
  rw [range.upper] at last
  cases last
  have int : ∀ s, BodyHistory.Index.Good (BodyHistory.Index.extent s) (some Check.Ty.int) :=
    fun _ => BodyHistory.Index.Good.some (BodyHistory.Index.Nominal.scalar (by trivial))
  constructor
  · intro e post site
    obtain ⟨child,proper⟩ := pair.left site (BodyLayout.Operand.interval range.upper (int _))
    exact keep (BodyLayout.Operand.wrap ⟨_,.inl run⟩ trace.body child proper)
  · intro e post site
    obtain ⟨child,proper⟩ := pair.right (BodyLayout.Operand.interval range.lower (int _)) site
    exact keep (BodyLayout.Operand.wrap ⟨_,.inl run⟩ trace.body child proper)

/-- The final read of the left slot can differ from the intrinsic type
after coercion. Its layout still agrees with the integer expectation. -/
theorem RangeVisit.noBits (visit : RangeVisit d before after l lo hi inc pos)
    (record : before.record = true)
    (domain : BodyStmt.TypeWrite.Survives cx visit.mid pos)
    (probe : BodyStmt.TypeWrite.Survives cx after l.sp) :
    (bvAt cx l.sp <|> bvAt cx pos) = none := by
  obtain ⟨_,read,_,exactType⟩ := BodyStmt.TypeWrite.agreement visit.right record domain
  obtain ⟨t,left,compat,_⟩ :=
    BodyStmt.TypeWrite.agreement visit.left (exprRecord visit.right record) probe
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr visit.left
  have int : Front.lay cx.st Front.layDepth t = some .int :=
    (BodyExpr.compatibleLayout compat).trans trace.intLayout
  change cx.tyAtRec cx.unit pos = _ at read
  simp only [bvAt,left,read,exactType rfl,visit.element,Bind.bind,Option.bind,int]
  rfl

/-- Range operands come from the actual checker visits. The
parent supplies writes at statement depth. Nested checks retain
their recording obligations, including those of bit-set elements. -/
def ProbeChildren (d j k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (before after : St) (l r : SExpr) (pending : Prop := True)
    (need : SExpr → Prop := fun _ => True) : Prop :=
  match r with
  | .mk (.range lo hi inc) pos =>
      ∀ visit : RangeVisit d before after l lo hi inc pos,
      (pending → BodyStmt.TypeWrite.Survives cx visit.mid pos) ∧
      (pending → BodyStmt.TypeWrite.Survives cx after l.sp) ∧
      (need l → BodyLimits.AtTypeScan j cx k l → ∃ u, trAt k Φ Γ cx .int l = .ok u) ∧
      (need lo → BodyLimits.AtTypeScan j cx k lo → ∃ u, trAt k Φ Γ cx .int lo = .ok u) ∧
      (need hi → BodyLimits.AtTypeScan j cx k hi → ∃ u, trAt k Φ Γ cx .int hi = .ok u)
  | _ => ∀ x m t start expected y u, ProbeOrder d before l r after x m t start expected y u →
    (pending → BodyStmt.TypeWrite.Survives cx u r.sp) ∧
    match bvAt cx l.sp <|> bvAt cx r.sp with
    | some (s,w) => (pending → BodyStmt.TypeWrite.Survives cx m l.sp) ∧
        (Front.lay cx.st Front.layDepth x.ty = some (.bv s w) →
          need l → BodyLimits.AtTypeScan j cx k l → ¬ BodyExpr.BVLiteral (.bv s w) l →
          ∃ a, trAt k Φ Γ cx (.bv s w) l = .ok a) ∧
        (Front.lay cx.st Front.layDepth y.ty = some (.set (.bv s w)) →
          need r →
          BitInputs d j k Φ Γ cx (.bv s w) start expected r y u pending)
    | none => ∀ σ, Front.lay cx.st Front.layDepth x.ty = some σ →
        Front.lay cx.st Front.layDepth y.ty = some (.set σ) →
        (need l → BodyLimits.AtTypeScan j cx k l → ∃ a, trAt k Φ Γ cx σ l = .ok a) ∧
        (need r → BodyLimits.Scanned j cx k (.value r) → ∃ b, tr k Φ Γ cx r = .ok ⟨.set σ,b⟩)

theorem probeChildren {j} (scan : ProbeScans j cx k l r)
    (record : before.record = true) (run : ProbeRun d before l r after)
    (children : ProbeChildren d j k Φ Γ cx before after l r) : ProbeTerms k Φ Γ cx l r := by
  obtain ⟨left,right⟩ := scan
  unfold ProbeChildren at children
  unfold ProbeTerms
  split at children
  · obtain ⟨visit⟩ := rangeVisit run
    obtain ⟨domain,probe,lhs,lo,hi⟩ := children visit
    erw [visit.noBits record (domain trivial) (probe trivial)]
    exact ⟨lhs trivial left,lo trivial right.1,hi trivial right.2⟩
  · rename_i ordinary
    split at right
    · rename_i lo hi inc eq
      obtain ⟨kind,pos⟩ := r
      change kind = _ at eq
      subst kind
      exact False.elim (ordinary _ _ _ _ rfl)
    · obtain ⟨x,m,t,start,expected,y,u,order⟩ := run
      obtain ⟨domain,terms⟩ := children x m t start expected y u order
      rw [probeBits_eq] at right
      cases hit : (bvAt cx l.sp <|> bvAt cx r.sp) with
      | some pair =>
        obtain ⟨s,w⟩ := pair
        rw [hit] at terms right
        obtain ⟨probe,lhs,rhs⟩ := terms
        obtain ⟨lt,rt⟩ := order.bits record (domain trivial) (probe trivial) right hit
        obtain ⟨_,read,layout⟩ := (order.probe record).1 (probe trivial)
        refine ⟨probeArgument left ?_ (lhs lt trivial left),bitSetTerm right
          (checkedBitChildren (order.rightRecord record) order.right rt right (rhs rt trivial))⟩
        intro _
        unfold BodyExpr.NumericRead
        simp only [read,Bind.bind,Option.bind,layout,lt]
      | none =>
        rw [hit] at terms right
        change BodyLimits.Scanned j cx k (.value r) at right
        obtain ⟨σ,lt,rt⟩ := order.layouts record (domain trivial) (.inl right)
        obtain ⟨lhs,rhs⟩ := terms σ lt rt
        change PlainProbe k Φ Γ cx l r
        unfold PlainProbe
        split
        · exact False.elim (ordinary _ _ _ _ rfl)
        · exact ⟨σ,lhs trivial left,rhs trivial right⟩

/-- Invert the binary dispatch and its fuel charges before selecting the
operands of the actual probe order. -/
theorem scannedMembership {j : Nat} {v : V} {z : St}
    (here : BodyExpr.ExprReached rs (d+1) before (.mk (.binary .in_ l r) sp)
      want raw after v z (k+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (scan : BodyLimits.Scanned (j+1) cx (k+1) (.value (.mk (.binary .in_ l r) sp)))
    (children : ∀ i, d = i+1 → ProbeRun i before l r after →
      ProbeChildren i j (k-1) Φ Γ cx before after l r) :
    BodyExpr.Ready (k+1) Φ Γ cx (.mk (.binary .in_ l r) sp) τ := by
  obtain ⟨room,visits⟩ := membershipScan plain scan
  cases d with
  | zero =>
    have checked := here.body
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k,Check.binaryAt.eq_1] at checked
    contradiction
  | succ i =>
    cases k with
    | zero => contradiction
    | succ n =>
      apply membership here plain
      exact fun run => probeChildren visits here.recording run (children i rfl run)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
