import Pipeline.Surface.Tr.Whole.Records.BodyExprTyped
import Pipeline.Surface.Tr.Whole.Records.BodyExprAddress
import Pipeline.Surface.Tr.Whole.Records.BodyExprProjection

/-! F0019, #440. Retain a nested type write through the checker wrappers
and through disjoint siblings in the same expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
variable {s b a u z : St} {w t : Option Check.Ty} {d n : Nat}
  {e x l r : SExpr} {sp : Span} {v y : V} {k : Focus}

private abbrev sitesOf := BodyLimits.Occurrence.visit

set_option maxHeartbeats 1200000 in
private theorem afterBody (h : State k a) (clear : k.clear e.sp)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (inner : (Check.exprInnerAt (d+1) e w).run b = .ok (v,s)) :
    State k s := by
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at inner
  have finish {m : Check.M V} (run : m.run a = .ok (v,s)) (safe : Slots.Safe k m) :
      State k s := (safe h run).1
  apply finish inner
  checker_slots

/-- A descendant whose write survives the given checker computation.
The occurrence walk has its own depth, independent of checker recursion. -/
structure During (b : St) (e : SExpr) (check : Check.M V) (x : SExpr) (u : St) : Prop where
  probe : ∀ {n m i s a}, Room x.sp (sitesOf n (.expr e)) 1 →
    State (focus m x.sp) s → (Check.actionCallAt i e).run s = .ok (none,a) →
    State (focus m x.sp) a
  cost : ∀ n, Cost x.sp (sitesOf n (.expr e)) 1
  keep : ∀ {n m v z}, State (focus m x.sp) b → b.record = true →
    Room x.sp (sitesOf n (.expr e)) 1 →
    check.run b = .ok (v,z) →
    State (save (focus m x.sp) u) z ∧ Snapshot (focus m x.sp) u

abbrev Nested (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty) :=
  During b e (Check.exprAt d e w)

abbrev InnerNested (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty) :=
  During b e (Check.exprInnerAt d e w)

theorem InnerNested.here (run : (Check.exprInnerAt (d+1) e w).run b = .ok (v,u)) :
    InnerNested (d+1) b e w e u := by
  refine ⟨?_,fun n => costRoot n e,?_⟩
  · intro n m i s a room h miss
    exact (Slots.probe (children room rfl) h miss).1
  intro n m y z h active room other
  rw [run] at other
  cases other
  have snap := snapshotInner h active room run
  exact ⟨snap.1,snap⟩

theorem Nested.here (run : (Check.exprAt d e w).run b = .ok (v,u)) :
    Nested d b e w e u := by
  refine ⟨?_,fun n => costRoot n e,?_⟩
  · intro n m i s a room h miss
    exact (Slots.probe (children room rfl) h miss).1
  intro n m y z h active room other
  rw [run] at other
  cases other
  have snap := atExpression h ⟨rfl,rfl⟩ rfl rfl room (fun r => (expectedResult r).1) run
  exact ⟨snap,snap,(((Pass.step d).exprAt e w).run (b := true) run).record.trans active⟩

theorem encloseEither (full : Bool) {kind : ExprKind} {sites : Nat → Collect}
    (quiet : ∀ {i s a}, (Check.actionCallAt i (.mk kind sp)).run s = .ok (none,a) → a = s)
    (walk : ∀ n, sitesOf (n+1) (.expr (.mk kind sp)) =
      (add .expression sp >>= fun _ => sites n))
    (cost : ∀ n, Cost x.sp (sites n) 1)
    (keep : ∀ {n m y a}, State (focus m x.sp) b → b.record = true →
      Room x.sp (sites n) 1 →
      (Check.exprBodyAt d (.mk kind sp) w).run b = .ok (y,a) →
      State (save (focus m x.sp) u) a ∧ Snapshot (focus m x.sp) u) :
    During b (.mk kind sp)
      (if full then Check.exprAt (d+2) (.mk kind sp) w
       else Check.exprInnerAt (d+1) (.mk kind sp) w) x u := by
  constructor
  · intro n m i s a _ h miss
    exact (quiet miss).symm ▸ h
  · rintro (_|n)
    · intro _ _ bad; contradiction
    rw [walk]
    exact Cost.seq growsAdd (cost n)
  rintro (_|n) m v z h active room run
  · obtain ⟨_,_,bad,_⟩ := room; contradiction
  rw [walk] at room
  obtain ⟨root,children⟩ := room.split growsAdd (cost n)
  have clear : (save (focus m x.sp) u).clear sp := fun _ => (root.none growsAdd).add
  have retain {y s} (inner : (Check.exprInnerAt (d+1) (.mk kind sp) w).run b = .ok (y,s)) :
      State (save (focus m x.sp) u) s ∧ Snapshot (focus m x.sp) u := by
    obtain ⟨a,body⟩ := innerRun inner
    obtain ⟨saved,recorded⟩ := keep h active children body
    exact ⟨afterBody (e := .mk kind sp) saved clear body inner,recorded⟩
  cases full with
  | false => exact retain run
  | true =>
    change (Check.exprAt (d+2) (.mk kind sp) w).run b = _ at run
    rw [Check.exprAt] at run
    obtain ⟨y,s,inner,meet⟩ := bindRun run
    obtain ⟨inside,recorded⟩ := retain inner
    exact ⟨(Safe.expectedV (.mk kind sp) _ _ clear inside meet).1,recorded⟩

private theorem enclose {kind : ExprKind} {sites : Nat → Collect}
    (quiet : ∀ {i s a}, (Check.actionCallAt i (.mk kind sp)).run s = .ok (none,a) → a = s)
    (walk : ∀ n, sitesOf (n+1) (.expr (.mk kind sp)) =
      (add .expression sp >>= fun _ => sites n))
    (cost : ∀ n, Cost x.sp (sites n) 1)
    (keep : ∀ {n m y a}, State (focus m x.sp) b → b.record = true →
      Room x.sp (sites n) 1 →
      (Check.exprBodyAt d (.mk kind sp) w).run b = .ok (y,a) →
      State (save (focus m x.sp) u) a ∧ Snapshot (focus m x.sp) u) :
    Nested (d+2) b (.mk kind sp) w x u :=
  encloseEither true quiet walk cost keep

local macro "noAction" : tactic =>
  `(tactic| (rintro (_|i) s a miss <;> cases miss <;> rfl))

theorem Nested.component {i isp} (p : Nested d b e none x u) :
    Nested (d+3) b (.mk (.component e i isp) sp) w x u := by
  apply enclose (sites := fun n => sitesOf n (.expr e)) (by noAction) (fun _ => rfl) p.cost
  intro n m y a h active room body
  obtain ⟨_,_,run,_⟩ := componentRun body
  exact p.keep h active room run

theorem During.field (full : Bool) {f} (p : Nested d b e none x u) :
    During b (.mk (.field e f) sp)
      (if full then Check.exprAt (d+3) (.mk (.field e f) sp) w
       else Check.exprInnerAt (d+2) (.mk (.field e f) sp) w) x u := by
  apply encloseEither full (sites := fun n => sitesOf n (.expr e) >>= fun _ => add .resolution f.span)
    (by noAction) (fun _ => rfl) (fun n => Cost.seq (p.cost n) growsAdd)
  intro n m y a h active room body
  obtain ⟨_,_,_,_,run,_,_,last⟩ := fieldRun body
  obtain ⟨saved,recorded⟩ := p.keep h active (room.split (p.cost n) growsAdd).1 run
  cases last with
  | stored _ _ eq => exact ⟨eq.symm ▸ saved,recorded⟩
  | derived _ _ write => exact ⟨(Safe.noteRes _ _ (by trivial) saved write).1,recorded⟩

theorem Nested.field {f} (p : Nested d b e none x u) :
    Nested (d+3) b (.mk (.field e f) sp) w x u :=
  During.field true p

theorem unaryEnd {op} (visit : op = UnaryOp.neg → ∀ i, e.k ≠ .int i)
    (body : (Check.exprBodyAt (d+1) (.mk (.unary op e) sp) w).run b = .ok (v,z)) :
    ∃ y, (Check.exprAt d e none).run b = .ok (y,z) := by
  rw [Check.exprBodyAt.eq_def] at body
  cases op <;> simp only [_root_.Surface.Expr.k,show (UnaryOp.neg == .neg) = true from rfl,
    show (UnaryOp.not == .neg) = false from rfl,
    Bool.false_eq_true,Bool.false_and,Bool.true_and,↓reduceIte] at body
  all_goals
    try
      split at body
      · exact False.elim (visit rfl _ (by assumption))
    obtain ⟨y,a,run,last⟩ := bindRun body
    split at last
    · cases last; exact ⟨_,run⟩
    obtain ⟨_,_,test,done⟩ := bindRun last
    unfold Check.expectTy at test
    split at test
    · cases test; cases done; exact ⟨_,run⟩
    · obtain ⟨_,_,_,rest⟩ := bindRun test
      obtain ⟨_,_,_,bad⟩ := bindRun rest
      contradiction

/-- Replay the nested scope through the actual binding, including
the checker's pattern step, then expose the tail and scope exit. -/
theorem letTailRun {stmt p tail}
    (enter : Check.enter.run b = .ok ((),s))
    (head : (BodyStmt.binding d stmt).run s = .ok ((),a))
    (body : (Check.exprBodyAt (d+2) (.mk (.block (.mk [stmt] tail p)) sp) w).run b = .ok (v,z)) :
    ∃ y m, (Check.exprAt d tail w).run a = .ok (y,m) ∧ Check.leave.run m = .ok ((),z) := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  rw [BodyStmt.blockRun] at body
  obtain ⟨_,_,entered,loop,exit⟩ := scopeRun body
  rw [enter] at entered
  cases entered
  obtain ⟨_,_,values,last⟩ := bindRun loop
  cases last
  obtain ⟨_,first,next⟩ := BodyStmt.valuesCons values
  rw [head] at first
  cases first
  exact ⟨_,_,next,exit⟩

theorem Nested.letTail {stmt p tail}
    (slot : Nested d a tail w x u)
    (enter : Check.enter.run b = .ok ((),s))
    (head : (BodyStmt.binding d stmt).run s = .ok ((),a)) :
    Nested (d+4) b (.mk (.block (.mk [stmt] tail p)) sp) w x u := by
  apply enclose (sites := fun n => sitesOf n (.block (.mk [stmt] tail p)))
    (by noAction) (fun _ => rfl)
  · intro n
    cases n with
    | zero => intro a z h; contradiction
    | succ n =>
      rw [sitesOf,blockSites]
      change Cost _ (suffixSites n [stmt] tail) 1
      rw [suffixCons,suffixNil]
      exact Cost.seq growsStmt (slot.cost n)
  intro n m y z h active room body
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [sitesOf,blockSites] at room
    change Room _ (suffixSites n [stmt] tail) 1 at room
    rw [suffixCons,suffixNil] at room
    obtain ⟨first,rest⟩ := room.split growsStmt (slot.cost n)
    have initial := (Safe.enter h enter).1
    have flag : s.record = true := by cases enter; exact active
    obtain ⟨prior,record⟩ := afterHead (act := false)
      (by exact child.stmt (d := n) fun _ => first.none growsStmt) initial head
    obtain ⟨_,_,checked,exit⟩ := letTailRun enter head body
    obtain ⟨saved,snap⟩ := slot.keep prior (record.trans flag) rest checked
    exact ⟨(Safe.leave saved exit).1,snap⟩

theorem Nested.unary {op} (p : Nested d b e none x u)
    (visit : op = UnaryOp.neg → ∀ i, e.k ≠ .int i) :
    Nested (d+3) b (.mk (.unary op e) sp) w x u := by
  apply enclose (sites := fun n => sitesOf n (.expr e)) (by noAction) (fun _ => rfl) p.cost
  intro n m y a h active room body
  obtain ⟨_,run⟩ := unaryEnd visit body
  exact p.keep h active room run


private def both (l r : SExpr) (n : Nat) : Collect :=
  sitesOf n (.expr l) >>= fun _ => sitesOf n (.expr r)

/-- The checker always visits the range container first. A subsequent
element check and either exit of the membership expression preserve
the saved address, even when translation visits only the bounds. -/
theorem During.rangeContainer {lo hi incl p} (full : Bool)
    (childSlot : Nested d b (.mk (.range lo hi incl) p) none x u) :
    During b (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp)
      (if full then Check.exprAt (d+4) (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp) w
       else Check.exprInnerAt (d+3) (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp) w) x u := by
  apply encloseEither full (sites := both l (.mk (.range lo hi incl) p)) (by noAction)
    (fun _ => rfl) (fun n => Cost.seq growsVisit (childSlot.cost n))
  intro n m y z h active room body
  obtain ⟨left,right⟩ := Room.split room growsVisit (childSlot.cost n)
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  rw [Check.binaryAt.eq_def] at body
  have probe : (Check.needsContext (.mk (.range lo hi incl) p)).run b = .ok (false,b) := rfl
  dsimp only at body
  rw [ite_eq_right (by intro h; contradiction)] at body
  rw [StateT.run_bind,probe,okBind] at body
  simp only [Bool.false_eq_true,↓reduceIte] at body
  obtain ⟨_,_,range,more⟩ := bindRun body
  obtain ⟨saved,snap⟩ := childSlot.keep h active right range
  split at more
  · obtain ⟨_,_,element,last⟩ := bindRun more
    cases last
    exact ⟨((Slots.step d).exprAt _ _ (by exact child.expr (d := n) fun _ => left.none growsVisit) saved element).1,snap⟩
  · obtain ⟨_,_,_,bad⟩ := bindRun more
    contradiction

/-- A bit-vector probe ends at its inner write. The literal set is
checked *after* the probe and under the width supplied by that write. -/
theorem During.bitProbe {post : St} (full : Bool) (literal : Check.literalSet r = true)
    (inner : (Check.exprInnerAt (d+1) l (some .int)).run b = .ok (v,u))
    (bits : Check.isBv v.ty = true)
    (slot : InnerNested (d+1) b l (some .int) x post) :
    During b (.mk (.binary .in_ l r) sp)
      (if full then Check.exprAt (d+5) (.mk (.binary .in_ l r) sp) w
       else Check.exprInnerAt (d+4) (.mk (.binary .in_ l r) sp) w) x post := by
  apply encloseEither full (sites := both l r) (by noAction) (fun _ => rfl)
    (fun n => Cost.seq (slot.cost n) growsVisit)
  intro n m y z h active room body
  obtain ⟨left,right⟩ := Room.split room (slot.cost n) growsVisit
  obtain ⟨saved,snap⟩ := slot.keep h active left inner
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  rw [Check.binaryAt.eq_def] at body
  dsimp only at body
  rw [ite_eq_left literal] at body
  obtain ⟨a,s,first,rest⟩ := bindRun body
  change (Check.exprInnerAt (d+1) l (some .int)).run b = _ at first
  rw [inner] at first
  cases first
  simp only [bits,↓reduceIte,pure_bind] at rest
  obtain ⟨_,_,last,done⟩ := bindRun rest
  cases done
  exact ⟨((Slots.step (d+1)).exprAt _ _ (by exact child.expr (d := n) fun _ => right.none growsVisit)
    saved last).1,snap⟩

theorem Nested.bitProbe (literal : Check.literalSet r = true)
    (inner : (Check.exprInnerAt (d+1) l (some .int)).run b = .ok (v,u))
    (bits : Check.isBv v.ty = true) :
    Nested (d+5) b (.mk (.binary .in_ l r) sp) w l u :=
  During.bitProbe true literal inner bits (.here inner)

variable {op : BinaryOp}

/-- Binary checks which dispatch to pairAt instead of propagating a
collection hint or evaluating an accumulator. -/
def UsesPair (op : BinaryOp) (l : SExpr) (w : Option Check.Ty) : Prop :=
  Paired op l ∨ ComparisonOp op ∨
    (TypedOp op ∧ sameLeft op l ≠ true ∧ (w.map Check.isSetOrSeq).getD false ≠ true)

/-- A skipped binary node and the same-operator left branches
between it and the first actual visit. -/
inductive ArithPrefix (op : BinaryOp) (x : SExpr) : SExpr → Prop where
  | here (branch : sameLeft op x = true) : ArithPrefix op x x
  | left {l r : SExpr} {sp : Span} (prev : ArithPrefix op x l) :
      ArithPrefix op x (.mk (.binary op l r) sp)

theorem ArithPrefix.same (p : ArithPrefix op x e) : sameLeft op e = true := by
  cases p with
  | here h => exact h
  | left => cases op <;> rfl

theorem ArithPrefix.cost (p : ArithPrefix op x e) (n : Nat) :
    Cost x.sp (sitesOf n (.expr e)) 1 := by
  induction p generalizing n with
  | here => exact costRoot n x
  | @left l r sp _ ih =>
    cases n with
    | zero => intro a z h; contradiction
    | succ n =>
      change Cost _ (add .expression sp >>= fun _ => both l r n) 1
      exact Cost.seq growsAdd (Cost.seq (ih n) growsVisit)

private theorem ArithSpine.away {j ty} (tree : ArithSpine op d ty j b e v z)
    (good : Good k e) (h : State k b) : State k z := by
  induction tree with
  | leaf _ run _ => exact ((Slots.step d).exprAt _ _ good h run).1
  | @branch _ _ _ _ l r _ _ _ _ _ run _ _ ih =>
    have kids : Good k l ∧ Good k r := good.ofExpr
    exact ((Slots.step d).exprAt _ _ kids.2 (ih kids.1 h) run).1

/-- The accumulator checks leaves and right operands only. No wrapper
at the prefix itself can fill the selected slot. -/
theorem ArithPrefix.preserve {j ty m} (p : ArithPrefix op x e)
    (tree : ArithSpine op d ty j b e v z)
    (room : Room x.sp (sitesOf n (.expr e)) 1)
    (h : State (focus m x.sp) b) : State (focus m x.sp) z := by
  induction p generalizing n j v z with
  | here branch =>
    cases tree with
    | leaf atomic => exact False.elim (atomic branch)
    | @branch _ _ _ _ l r _ _ _ sp left run =>
      have kids : Good (focus m sp) l ∧
          Good (focus m sp) r := children room rfl
      exact ((Slots.step d).exprAt _ _ kids.2 (left.away kids.1 h) run).1
  | @left l r sp prev ih =>
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      change Room _ (add .expression sp >>= fun _ => both l r n) 1 at room
      have rest := (room.split growsAdd (Cost.seq (prev.cost n) growsVisit)).2
      obtain ⟨left,right⟩ := Room.split rest (prev.cost n) growsVisit
      cases tree with
      | leaf atomic => exact False.elim (atomic (ArithPrefix.left prev).same)
      | branch tree run =>
        exact ((Slots.step d).exprAt _ _ (by exact child.expr (d := n) fun _ => right.none growsVisit)
          (ih tree left) run).1

private theorem retainPrefix {x} (full : Bool) (p : ArithPrefix op x l)
    (preserve : ∀ {n m y a}, State (focus m x.sp) b →
      Room x.sp (sitesOf n (.expr l)) 1 →
      (Check.exprBodyAt (d+2) (.mk (.binary op l r) sp) w).run b = .ok (y,a) →
      ∃ z hint v, State (focus m x.sp) z ∧
        (Check.exprAt d r hint).run z = .ok (v,a)) :
    During b (.mk (.binary op l r) sp)
      (if full then Check.exprAt (d+4) (.mk (.binary op l r) sp) w
       else Check.exprInnerAt (d+3) (.mk (.binary op l r) sp) w) x b := by
  apply encloseEither full (sites := both l r) (by noAction)
    (fun _ => rfl) (fun n => Cost.seq (p.cost n) growsVisit)
  intro n m y a h active room body
  obtain ⟨left,right⟩ := Room.split room (p.cost n) growsVisit
  obtain ⟨z,hint,v,prev,run⟩ := preserve h left body
  have saved := ((Slots.step d).exprAt _ _ (by exact child.expr (d := n) fun _ => right.none growsVisit) prev run).1
  have empty : (focus m x.sp).key.value b = none := by
    have read := h.stored
    simp only [focus,Address.stored,Address.value] at read ⊢
    cases eq : m.owner <;> rw [eq] at read <;> first | exact read | exact read.1
  unfold Snapshot
  rw [save,empty]
  exact ⟨saved,h,active⟩

theorem During.arithmetic {x} (full : Bool) (kind : Arithmetic op)
    (p : ArithPrefix op x l) :
    During b (.mk (.binary op l r) sp)
      (if full then Check.exprAt (d+4) (.mk (.binary op l r) sp) w
       else Check.exprInnerAt (d+3) (.mk (.binary op l r) sp) w) x b := by
  apply retainPrefix full p
  intro n m y a h left body
  obtain ⟨_,_,pair | ⟨_,_,depth,tree⟩⟩ := arithmeticRun kind body
  · exact False.elim (pair.1 p.same)
  cases depth
  cases tree with
  | branch prev run =>
    exact ⟨_,_,_,p.preserve prev left h,run⟩

private theorem Spine.away {j} (tree : Spine op d j b e z)
    (good : Good k e) (h : State k b) : State k z := by
  induction tree with
  | leaf _ run => exact ((Slots.step d).exprAt _ _ good h run).1
  | @branch _ _ l _ r _ _ _ _ _ run ih =>
    have kids : Good k l ∧ Good k r := good.ofExpr
    exact ((Slots.step d).exprAt _ _ kids.2 (ih kids.1 h) run).1

private theorem notBoolLeaf {e : SExpr} (flat : op = .and ∨ op = .or)
    (same : sameLeft op e = true)
    (atomic : op = .implies ∨ ∀ l r sp, e ≠ _root_.Surface.Expr.mk (.binary op l r) sp) :
    False := by
  rcases atomic with bad | atom
  · rcases flat with rfl | rfl <;> contradiction
  obtain ⟨kind,sp⟩ := e
  cases kind <;> simp [sameLeft,Expr.k] at same
  case binary other l r =>
    rcases flat with rfl | rfl <;> cases other <;> try contradiction
    all_goals exact atom l r sp rfl

/-- The Boolean accumulator checks the first operand and then the
right siblings. A skipped and/or prefix receives no wrapper write. -/
theorem ArithPrefix.boolean {j m} (p : ArithPrefix op x e)
    (flat : op = .and ∨ op = .or) (tree : Spine op d j b e z)
    (room : Room x.sp (sitesOf n (.expr e)) 1)
    (h : State (focus m x.sp) b) : State (focus m x.sp) z := by
  induction p generalizing n j z with
  | here branch =>
    cases tree with
    | leaf atomic => exact False.elim (notBoolLeaf flat branch atomic)
    | @branch _ _ l _ r _ _ sp _ left run =>
      have kids : Good (focus m sp) l ∧ Good (focus m sp) r := children room rfl
      exact ((Slots.step d).exprAt _ _ kids.2 (left.away kids.1 h) run).1
  | @left l r sp prev ih =>
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      change Room _ (add .expression sp >>= fun _ => both l r n) 1 at room
      have rest := (room.split growsAdd (Cost.seq (prev.cost n) growsVisit)).2
      obtain ⟨left,right⟩ := Room.split rest (prev.cost n) growsVisit
      cases tree with
      | leaf atomic => exact False.elim (notBoolLeaf flat (ArithPrefix.left prev).same atomic)
      | branch _ tree run =>
        exact ((Slots.step d).exprAt _ _ (by exact child.expr (d := n) fun _ => right.none growsVisit)
          (ih tree left) run).1

theorem During.boolean {x} (full : Bool) (flat : op = .and ∨ op = .or)
    (p : ArithPrefix op x l) :
    During b (.mk (.binary op l r) sp)
      (if full then Check.exprAt (d+4) (.mk (.binary op l r) sp) w
       else Check.exprInnerAt (d+3) (.mk (.binary op l r) sp) w) x b := by
  apply retainPrefix full p
  intro n m y a h left body
  have log : Logical op := flat.imp_right Or.inl
  obtain ⟨_,depth,_,tree⟩ := logicRun log body
  cases depth
  cases tree with
  | branch _ prev run =>
    exact ⟨_,_,_,p.boolean flat prev left h,run⟩

private theorem pairBody (kind : UsesPair op l w)
    (run : (Check.exprBodyAt (d+4) (.mk (.binary op l r) sp) w).run b = .ok (y,z)) :
    ∃ p q a, (Check.pairAt (d+1) l r).run b = .ok ((p,q),a) ∧
      (Check.binaryValuesAt (d+1) op p q sp).run a = .ok (y,z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  have single : (Check.defaultBinaryAt (d+2) op l r w sp).run b = .ok (y,z) := by
    rw [Check.binaryAt.eq_def] at run
    rcases kind with (⟨_,kind⟩ | ⟨kind,atomic⟩) | (kind | rfl) | ⟨kind,atomic,_⟩
    · cases kind <;> exact run
    · unfold sameLeft at atomic
      dsimp only at run
      generalize l.k = lk at atomic run
      cases kind <;> cases lk <;> first | exact run | rw [ite_eq_right atomic] at run; exact run
    · cases kind <;> exact run
    · exact run
    · have branch : (if sameLeft op l then Check.typedChainAt (d+2) op l r w sp
          else Check.defaultBinaryAt (d+2) op l r w sp).run b = .ok (y,z) := by cases kind <;> exact run
      rwa [ite_eq_right atomic] at branch
  have both : (Check.pairAt (d+1) l r >>= fun pq =>
        Check.binaryValuesAt (d+1) op pq.1 pq.2 sp).run b = .ok (y,z) := by
    rw [Check.defaultBinaryAt.eq_def] at single
    rcases kind with (⟨_,kind⟩ | ⟨kind,_⟩) | (kind | rfl) | ⟨kind,_,infer⟩
    · cases kind <;> exact single
    · cases kind <;> exact single
    · cases kind <;> exact single
    · exact single
    · dsimp only at single
      cases kind <;> simp only [infer,Bool.true_and,Bool.false_eq_true,↓reduceIte] at single <;>
        exact single
  obtain ⟨⟨_,_⟩,_,pair,next⟩ := bindRun both
  exact ⟨_,_,_,pair,next⟩

private theorem siblingEnd {p q}
    (order : LeftFirst b l r)
    (lhs : (Check.exprAt (d+2) l none).run b = .ok (v,a))
    (inner : (Check.exprInnerAt (d+1) r (some (Check.siblingTy v.ty))).run a = .ok (y,u))
    (pair : (Check.pairAt (d+3) l r).run b = .ok ((p,q),z)) : z = u := by
  obtain ⟨_,_,left,right,no,first⟩ := order
  rw [Check.pairAt.eq_def] at pair
  dsimp only at pair
  unfold literalFirst at no
  rw [StateT.run_bind,right,okBind,ite_eq_right no,StateT.run_bind,left,okBind,
    StateT.run_bind,right,okBind,ite_eq_right first,StateT.run_bind,lhs,okBind,
    Check.pairRhsAt.eq_def] at pair
  dsimp only at pair
  rw [StateT.run_bind,inner,okBind] at pair
  exact joinedState pair

theorem During.sibling {post : St} (full : Bool) (kind : UsesPair op l w) (order : LeftFirst b l r)
    (lhs : (Check.exprAt (d+2) l none).run b = .ok (v,a))
    (inner : (Check.exprInnerAt (d+1) r (some (Check.siblingTy v.ty))).run a = .ok (y,u))
    (slot : InnerNested (d+1) a r (some (Check.siblingTy v.ty)) x post) :
    During b (.mk (.binary op l r) sp)
      (if full then Check.exprAt (d+8) (.mk (.binary op l r) sp) w
       else Check.exprInnerAt (d+7) (.mk (.binary op l r) sp) w) x post := by
  apply encloseEither full (sites := both l r) (by noAction) (fun _ => rfl)
    (fun n => Cost.seq growsVisit (slot.cost n))
  intro n m val out h active room body
  obtain ⟨left,right⟩ := Room.split room growsVisit (slot.cost n)
  have prior := ((Slots.step (d+2)).exprAt _ _ (by exact child.expr (d := n) fun _ => left.none growsVisit) h lhs).1
  have flag := (((Pass.step (d+2)).exprAt _ _).run (b := true) lhs).record.trans active
  obtain ⟨saved,snap⟩ := slot.keep prior flag right inner
  obtain ⟨_,_,_,pair,last⟩ := pairBody kind body
  rw [siblingEnd order lhs inner pair] at last
  exact ⟨((Slots.step (d+3)).binaryValuesAt _ _ _ _ saved last).1,snap⟩

theorem Nested.sibling (kind : UsesPair op l w) (order : LeftFirst b l r)
    (lhs : (Check.exprAt (d+2) l none).run b = .ok (v,a))
    (inner : (Check.exprInnerAt (d+1) r (some (Check.siblingTy v.ty))).run a = .ok (y,u)) :
    Nested (d+8) b (.mk (.binary op l r) sp) w r u :=
  During.sibling true kind order lhs inner (.here inner)

private theorem typedNext {p q} (input : Good k r) (h : State k b)
    (run : (TypedOp.next op d w v r).run b = .ok ((p,q),a)) :
    State k a := by
  unfold TypedOp.next at run
  split at run
  · obtain ⟨_,_,right,done⟩ := bindRun run
    cases done
    exact ((Slots.step d).exprAt _ _ input h right).1
  · exact ((Slots.step d).pairRhsAt _ _ input h run).1

/-- The first step reads two source expressions. Later steps read
only the right operand and combine it with the accumulator. -/
private theorem typedChildren (tree : TypedOp.Spine op d w b e v z)
    (good : Good k e.k) (h : State k b) : State k z := by
  induction tree with
  | start _ pair combine =>
    obtain ⟨left,right⟩ := good.takeExprKind_binary
    refine ((Slots.step d).binaryValuesAt _ _ _ _ ?_ combine).1
    unfold TypedOp.first at pair
    split at pair
    · obtain ⟨_,_,first,rest⟩ := bindRun pair
      obtain ⟨_,_,second,done⟩ := bindRun rest
      cases done
      exact ((Slots.step d).exprAt _ _ right ((Slots.step d).exprAt _ _ left h first).1 second).1
    · exact ((Slots.step d).pairAt _ _ left right h pair).1
  | extend prev pair combine ih =>
    obtain ⟨left,right⟩ := good.takeExprKind_binary
    exact ((Slots.step d).binaryValuesAt _ _ _ _ (typedNext right (ih left.ofExpr) pair) combine).1

theorem ArithPrefix.typed {m} (p : ArithPrefix op x e)
    (tree : TypedOp.Spine op d w b e v z)
    (room : Room x.sp (sitesOf n (.expr e)) 1)
    (h : State (focus m x.sp) b) : State (focus m x.sp) z := by
  induction p generalizing n v z with
  | here _ =>
    obtain ⟨l,r,sp,rfl⟩ : ∃ l r sp, x = .mk (.binary op l r) sp := by
      cases tree <;> exact ⟨_,_,_,rfl⟩
    have kids : Good (focus m sp) l ∧ Good (focus m sp) r := children room rfl
    exact typedChildren tree kids h
  | @left l r sp prev ih =>
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      change Room _ (add .expression sp >>= fun _ => both l r n) 1 at room
      have rest := (room.split growsAdd (Cost.seq (prev.cost n) growsVisit)).2
      obtain ⟨left,right⟩ := Room.split rest (prev.cost n) growsVisit
      cases tree with
      | start atomic => exact False.elim (atomic prev.same)
      | extend tree pair combine =>
        have input : Good (focus m x.sp) r := child.expr fun _ => right.none growsVisit
        exact ((Slots.step d).binaryValuesAt _ _ _ _
          (typedNext input (ih tree left) pair) combine).1

/-- At the actual parent, the left operand is a typed prefix, so
the checker must extend a fold. Its last right operand can use a
collection hint or the sibling path. Neither stamps the prefix. -/
theorem During.typed {x} (full : Bool) (kind : TypedOp op)
    (p : ArithPrefix op x l) :
    During b (.mk (.binary op l r) sp)
      (if full then Check.exprAt (d+5) (.mk (.binary op l r) sp) w
       else Check.exprInnerAt (d+4) (.mk (.binary op l r) sp) w) x b := by
  apply encloseEither full (sites := both l r) (by noAction)
    (fun _ => rfl) (fun n => Cost.seq (p.cost n) growsVisit)
  intro n m y a h active room body
  obtain ⟨left,right⟩ := Room.split room (p.cost n) growsVisit
  obtain ⟨i,depth,tree⟩ := TypedOp.recover kind body
  cases depth
  cases tree with
  | start atomic => exact False.elim (atomic p.same)
  | extend tree pair combine =>
    have input : Good (focus m x.sp) r := child.expr fun _ => right.none growsVisit
    have prior := typedNext input (p.typed tree left h) pair
    have saved := ((Slots.step d).binaryValuesAt _ _ _ _ prior combine).1
    have empty : (focus m x.sp).key.value b = none := by
      have read := h.stored
      simp only [focus,Address.stored,Address.value] at read ⊢
      cases eq : m.owner <;> rw [eq] at read <;> first | exact read | exact read.1
    unfold Snapshot
    rw [save,empty]
    exact ⟨saved,h,active⟩

private theorem spineSame (tree : TypedOp.Spine op d w b l v a) : sameLeft op l = true := by
  cases tree <;> simp [sameLeft,Expr.k] <;> cases op <;> rfl

/-- When the right operand is checked against an accumulator, replay
the entire prefix at its original depth. It fixes the accumulator and
cannot write the address of the right operand. -/
private theorem beforeSibling (infer : (w.map Check.isSetOrSeq).getD false ≠ true)
    (tree : TypedOp.Spine op d w b l v a) (other : TypedOp.Spine op d w b l y z)
    (good : Good k l) (h : State k b) (active : b.record = true) :
    v = y ∧ a = z ∧ State k a ∧ a.record = true := by
  induction tree generalizing y z with
  | @start s a l r sp p q v atomic pair next =>
    cases other with
    | extend left => exact False.elim (atomic (spineSame left))
    | start _ both finish =>
      rw [pair] at both
      cases both
      rw [next] at finish
      cases finish
      have kids : Good k l ∧ Good k r := good.ofExpr
      rw [TypedOp.first,ite_eq_right infer] at pair
      have pre := ((Slots.step d).pairAt _ _ kids.1 kids.2 h pair).1
      have flag := (((Pass.step d).pairAt _ _).run (b := true) pair).record.trans active
      exact ⟨rfl,rfl,((Slots.step d).binaryValuesAt _ _ _ _ pre next).1,
        (((Pass.step d).binaryValuesAt _ _ _ _).run (b := true) next).record.trans flag⟩
  | @extend t s a l r sp prev p q v tree pair next ih =>
    cases other with
    | start atomic => exact False.elim (atomic (spineSame tree))
    | extend left both finish =>
      have kids : Good k l ∧ Good k r := good.ofExpr
      obtain ⟨rfl,rfl,prior,on⟩ := ih left kids.1
      rw [pair] at both
      cases both
      rw [next] at finish
      cases finish
      rw [TypedOp.next,ite_eq_right infer] at pair
      have pre := ((Slots.step d).pairRhsAt _ _ kids.2 prior pair).1
      have flag := (((Pass.step d).pairRhsAt _ _).run (b := true) pair).record.trans on
      exact ⟨rfl,rfl,((Slots.step d).binaryValuesAt _ _ _ _ pre next).1,
        (((Pass.step d).binaryValuesAt _ _ _ _).run (b := true) next).record.trans flag⟩

theorem During.typedSibling {post : St} (full : Bool) {i} (kind : TypedOp op)
    (prev : TypedOp.Sibling op w b l r i (d+2) v a)
    (inner : (Check.exprInnerAt (d+1) r (some (Check.siblingTy v.ty))).run a = .ok (y,u))
    (slot : InnerNested (d+1) a r (some (Check.siblingTy v.ty)) x post) :
    During b (.mk (.binary op l r) sp)
      (if full then Check.exprAt (i+5) (.mk (.binary op l r) sp) w
       else Check.exprInnerAt (i+4) (.mk (.binary op l r) sp) w) x post := by
  cases prev with
  | head atomic infer order lhs =>
    exact During.sibling full (.inr (.inr ⟨kind,atomic,infer⟩)) order lhs inner slot
  | later infer prefixRun =>
    apply encloseEither full (sites := both l r) (by noAction) (fun _ => rfl)
      (fun n => Cost.seq growsVisit (slot.cost n))
    intro n m val out h active room body
    obtain ⟨left,right⟩ := Room.split room growsVisit (slot.cost n)
    obtain ⟨i,depth,tree⟩ := TypedOp.recover kind body
    cases depth
    cases tree with
    | start atomic => exact False.elim (atomic (spineSame prefixRun))
    | extend other pair last =>
      have good : Good (focus m x.sp) l := child.expr fun _ => left.none growsVisit
      obtain ⟨rfl,rfl,prior,flag⟩ := beforeSibling infer prefixRun other good h active
      obtain ⟨saved,snap⟩ := slot.keep prior flag right inner
      rw [TypedOp.next,ite_eq_right infer,Check.pairRhsAt.eq_def] at pair
      dsimp only at pair
      rw [StateT.run_bind,inner,okBind] at pair
      rw [joinedState pair] at last
      exact ⟨((Slots.step (d+2)).binaryValuesAt _ _ _ _ saved last).1,snap⟩

theorem Nested.typedSibling {i} (kind : TypedOp op)
    (prev : TypedOp.Sibling op w b l r i (d+2) v a)
    (inner : (Check.exprInnerAt (d+1) r (some (Check.siblingTy v.ty))).run a = .ok (y,u)) :
    Nested (i+5) b (.mk (.binary op l r) sp) w r u :=
  During.typedSibling true kind prev inner (.here inner)

private theorem onLeft (full : Bool) {kind : ExprKind}
    (quiet : ∀ {i s a}, (Check.actionCallAt i (.mk kind sp)).run s = .ok (none,a) → a = s)
    (walk : ∀ n, sitesOf (n+1) (.expr (.mk kind sp)) =
      (add .expression sp >>= fun _ => both l r n))
    (p : Nested d b l t x u)
    (children : ∀ {v z}, (Check.exprBodyAt (d+1) (.mk kind sp) w).run b = .ok (v,z) →
      ∃ a y q h, (Check.exprAt d l t).run b = .ok (y,a) ∧
        (Check.exprAt d r q).run a = .ok (h,z)) :
    During b (.mk kind sp)
      (if full then Check.exprAt (d+3) (.mk kind sp) w
       else Check.exprInnerAt (d+2) (.mk kind sp) w) x u := by
  apply encloseEither full quiet walk (fun n => Cost.seq (p.cost n) growsVisit)
  intro n m y z h active room body
  obtain ⟨_,_,_,_,first,last⟩ := children body
  obtain ⟨left,right⟩ := Room.split room (p.cost n) growsVisit
  obtain ⟨saved,recorded⟩ := p.keep h active left first
  exact ⟨((Slots.step d).exprAt _ _ (by exact child.expr (d := n) fun _ => right.none growsVisit) saved last).1,
    recorded⟩

private theorem onRight (full : Bool) {kind : ExprKind}
    (quiet : ∀ {i s a}, (Check.actionCallAt i (.mk kind sp)).run s = .ok (none,a) → a = s)
    (walk : ∀ n, sitesOf (n+1) (.expr (.mk kind sp)) =
      (add .expression sp >>= fun _ => both l r n))
    (p : Nested d a r t x u)
    (children : ∀ {v z}, (Check.exprBodyAt (d+1) (.mk kind sp) w).run b = .ok (v,z) →
      ∃ q y h, (Check.exprAt d l q).run b = .ok (y,a) ∧
        (Check.exprAt d r t).run a = .ok (h,z)) :
    During b (.mk kind sp)
      (if full then Check.exprAt (d+3) (.mk kind sp) w
       else Check.exprInnerAt (d+2) (.mk kind sp) w) x u := by
  apply encloseEither full quiet walk (fun n => Cost.seq growsVisit (p.cost n))
  intro n m y z h active room body
  obtain ⟨_,_,_,first,last⟩ := children body
  obtain ⟨left,right⟩ := Room.split room growsVisit (p.cost n)
  have prior := ((Slots.step d).exprAt _ _ (by exact child.expr (d := n) fun _ => left.none growsVisit) h first).1
  have flag := (((Pass.step d).exprAt _ _).run (b := true) first).record.trans active
  exact p.keep prior flag right last

theorem During.indexed (full : Bool) (p : Nested d b l none x u) :
    During b (.mk (.index l r) sp)
      (if full then Check.exprAt (d+3) (.mk (.index l r) sp) w
       else Check.exprInnerAt (d+2) (.mk (.index l r) sp) w) x u := by
  apply onLeft full (r := r) (by noAction) (fun _ => rfl) p
  intro v z body
  obtain ⟨_,_,_,_,first,_,last⟩ := indexRun body
  exact ⟨_,_,_,_,first,last⟩

theorem Nested.indexed (p : Nested d b l none x u) :
    Nested (d+3) b (.mk (.index l r) sp) w x u :=
  During.indexed true p

theorem During.indexKey (full : Bool) {k ty} (p : Nested d a r (some k) x u)
    (base : (Check.exprAt d l none).run b = .ok (v,a)) (dom : Domain ty v.ty k) :
    During b (.mk (.index l r) sp)
      (if full then Check.exprAt (d+3) (.mk (.index l r) sp) w
       else Check.exprInnerAt (d+2) (.mk (.index l r) sp) w) x u := by
  apply onRight full (l := l) (by noAction) (fun _ => rfl) p
  intro y z body
  obtain ⟨_,_,_,_,first,domain,last⟩ := indexRun body
  rw [base] at first
  cases first
  generalize v.ty = baseTy at dom domain
  cases dom <;> cases domain <;> exact ⟨_,_,_,base,last⟩

theorem Nested.indexKey {k ty} (p : Nested d a r (some k) x u)
    (base : (Check.exprAt d l none).run b = .ok (v,a)) (dom : Domain ty v.ty k) :
    Nested (d+3) b (.mk (.index l r) sp) w x u :=
  During.indexKey true p base dom

section
variable {before after : St} {want : Option Check.Ty}

/-- Recover both checked endpoints and their sequencing. Neither endpoint
is inferred from the other's type. -/
theorem intervalRun {lo hi : SExpr} {inclusive : Bool}
    (run : (Check.exprBodyAt (d+1) (.mk (.range lo hi inclusive) sp) want).run before =
      .ok (v,after)) :
    v.ty = .set .int ∧ ∃ a mid b,
      (Check.exprAt d lo (some .int)).run before = .ok (a,mid) ∧
      (Check.exprAt d hi (some .int)).run mid = .ok (b,after) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨a,mid,left,rest⟩ := BodyHistory.bindRun run
  obtain ⟨b,last,right,doneEq⟩ := BodyHistory.bindRun rest
  change Except.ok (ε := Check.Diag) (({ ty := .set .int } : V),last) = .ok (v,after) at doneEq
  cases doneEq
  exact ⟨rfl,a,mid,b,left,right⟩

end

theorem During.endpoint (full : Bool) {incl} (p : Nested d a e (some .int) x u)
    (pos : (e = l ∧ a = b) ∨
      (e = r ∧ ∃ y, (Check.exprAt d l (some .int)).run b = .ok (y,a))) :
    During b (.mk (.range l r incl) sp)
      (if full then Check.exprAt (d+3) (.mk (.range l r incl) sp) w
       else Check.exprInnerAt (d+2) (.mk (.range l r incl) sp) w) x u := by
  rcases pos with ⟨rfl,rfl⟩ | ⟨rfl,_,base⟩
  · apply onLeft full (r := r) (by noAction) (fun _ => rfl) p
    intro v z body
    obtain ⟨_,_,_,_,first,last⟩ := intervalRun body
    exact ⟨_,_,_,_,first,last⟩
  · apply onRight full (l := l) (by noAction) (fun _ => rfl) p
    intro v z body
    obtain ⟨_,_,_,_,first,last⟩ := intervalRun body
    rw [base] at first
    cases first
    exact ⟨_,_,_,base,last⟩

theorem Nested.endpoint {incl} (p : Nested d a e (some .int) x u)
    (pos : (e = l ∧ a = b) ∨
      (e = r ∧ ∃ y, (Check.exprAt d l (some .int)).run b = .ok (y,a))) :
    Nested (d+3) b (.mk (.range l r incl) sp) w x u :=
  During.endpoint true p pos

private def tupleSites (n : Nat) (xs : List SExpr) : Collect :=
  xs.forM fun e => sitesOf n (.expr e)

private theorem afterItems {xs ws vs} (items : Items d b xs ws z vs)
    (apart : Slots.Apart k.key.span (tupleSites n xs)) (h : State k b) :
    State k z := by
  induction items with
  | nil => exact h
  | cons first _ ih =>
    obtain ⟨one,more⟩ := apart.seq growsVisit (growsList fun _ => growsVisit)
    exact ih more ((Slots.step d).exprAt _ _ (child.expr fun _ => one) h first).1

private theorem elementCost {xs ws i j} (pos : Element d b xs ws i a e t j)
    (p : Nested d a e t x u) (n : Nat) : Cost x.sp (tupleSites n xs) 1 := by
  induction pos with
  | here => exact Cost.seq (p.cost n) (growsList fun _ => growsVisit)
  | later _ _ ih => exact Cost.seq growsVisit (ih p)

private theorem elementKeep {xs ws i j vs m} (pos : Element d b xs ws i a e t j)
    (p : Nested d a e t x u) (items : Items d b xs ws z vs)
    (h : State (focus m x.sp) b) (active : b.record = true)
    (room : Room x.sp (tupleSites n xs) 1) :
    State (save (focus m x.sp) u) z ∧ Snapshot (focus m x.sp) u := by
  induction pos generalizing vs with
  | here =>
    cases items with
    | cons first rest =>
      obtain ⟨one,more⟩ := room.split (p.cost n) (growsList fun _ => growsVisit)
      obtain ⟨saved,recorded⟩ := p.keep h active one first
      exact ⟨afterItems (n := n) rest (more.none (growsList fun _ => growsVisit)) saved,recorded⟩
  | later run pos ih =>
    cases items with
    | cons first rest =>
      rw [run] at first
      cases first
      obtain ⟨one,more⟩ := room.split growsVisit (elementCost pos p n)
      exact ih p rest ((Slots.step d).exprAt _ _ (by exact child.expr (d := n) fun _ => one.none growsVisit) h run).1
        ((((Pass.step d).exprAt _ _).run (b := true) run).record.trans active) more

theorem During.item (full : Bool) {xs i j} (p : Nested d a e t x u)
    (pos : Element d b xs (tupleWants xs w) i a e t j) :
    During b (.mk (.tuple xs) sp)
      (if full then Check.exprAt (d+3) (.mk (.tuple xs) sp) w
       else Check.exprInnerAt (d+2) (.mk (.tuple xs) sp) w) x u := by
  apply encloseEither full (sites := fun n => tupleSites n xs) (by noAction) (fun _ => rfl) (elementCost pos p)
  intro n m y z h active room body
  obtain ⟨_,items,_⟩ := tupleRun body
  exact elementKeep pos p items h active room

theorem Nested.item {xs i j} (p : Nested d a e t x u)
    (pos : Element d b xs (tupleWants xs w) i a e t j) :
    Nested (d+3) b (.mk (.tuple xs) sp) w x u :=
  During.item true p pos

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
