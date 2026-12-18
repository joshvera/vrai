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

/-- A descendant whose last type write survives a full enclosing check. The occurrence walk has
its own depth, independent of checker recursion. -/
structure Nested (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty)
    (x : SExpr) (u : St) : Prop where
  probe : ∀ {n m i s a}, Room x.sp (sitesOf n (.expr e)) 1 →
    State (focus m x.sp) s → (Check.actionCallAt i e).run s = .ok (none,a) →
    State (focus m x.sp) a
  cost : ∀ n, Cost x.sp (sitesOf n (.expr e)) 1
  keep : ∀ {n m v z}, State (focus m x.sp) b → b.record = true →
    Room x.sp (sitesOf n (.expr e)) 1 →
    (Check.exprAt d e w).run b = .ok (v,z) →
    State (save (focus m x.sp) u) z ∧ Snapshot (focus m x.sp) u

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

private theorem enclose {kind : ExprKind} {sites : Nat → Collect}
    (quiet : ∀ {i s a}, (Check.actionCallAt i (.mk kind sp)).run s = .ok (none,a) → a = s)
    (walk : ∀ n, sitesOf (n+1) (.expr (.mk kind sp)) =
      (add .expression sp >>= fun _ => sites n))
    (cost : ∀ n, Cost x.sp (sites n) 1)
    (keep : ∀ {n m y a}, State (focus m x.sp) b → b.record = true →
      Room x.sp (sites n) 1 →
      (Check.exprBodyAt d (.mk kind sp) w).run b = .ok (y,a) →
      State (save (focus m x.sp) u) a ∧ Snapshot (focus m x.sp) u) :
    Nested (d+2) b (.mk kind sp) w x u := by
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
  rw [Check.exprAt] at run
  obtain ⟨y,s,inner,meet⟩ := bindRun run
  obtain ⟨a,body⟩ := innerRun inner
  obtain ⟨saved,recorded⟩ := keep h active children body
  have inside := afterBody (e := .mk kind sp) saved clear body inner
  exact ⟨(Safe.expectedV (.mk kind sp) _ _ clear inside meet).1,recorded⟩

local macro "noAction" : tactic =>
  `(tactic| (rintro (_|i) s a miss <;> cases miss <;> rfl))

theorem Nested.component {i isp} (p : Nested d b e none x u) :
    Nested (d+3) b (.mk (.component e i isp) sp) w x u := by
  apply enclose (sites := fun n => sitesOf n (.expr e)) (by noAction) (fun _ => rfl) p.cost
  intro n m y a h active room body
  obtain ⟨_,_,run,_⟩ := componentRun body
  exact p.keep h active room run

theorem Nested.field {f} (p : Nested d b e none x u) :
    Nested (d+3) b (.mk (.field e f) sp) w x u := by
  apply enclose (sites := fun n => sitesOf n (.expr e) >>= fun _ => add .resolution f.span)
    (by noAction) (fun _ => rfl) (fun n => Cost.seq (p.cost n) growsAdd)
  intro n m y a h active room body
  obtain ⟨_,_,_,_,run,_,_,last⟩ := fieldRun body
  obtain ⟨saved,recorded⟩ := p.keep h active (room.split (p.cost n) growsAdd).1 run
  cases last with
  | stored _ _ eq => exact ⟨eq.symm ▸ saved,recorded⟩
  | derived _ _ write => exact ⟨(Safe.noteRes _ _ saved write).1,recorded⟩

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

theorem Nested.unary {op} (p : Nested d b e none x u)
    (visit : op = UnaryOp.neg → ∀ i, e.k ≠ .int i) :
    Nested (d+3) b (.mk (.unary op e) sp) w x u := by
  apply enclose (sites := fun n => sitesOf n (.expr e)) (by noAction) (fun _ => rfl) p.cost
  intro n m y a h active room body
  obtain ⟨_,run⟩ := unaryEnd visit body
  exact p.keep h active room run


private def both (l r : SExpr) (n : Nat) : Collect :=
  sitesOf n (.expr l) >>= fun _ => sitesOf n (.expr r)

/-- A bit-vector probe ends at its inner write. The literal set is
checked *after* the probe and under the width supplied by that write. -/
theorem Nested.bitProbe (literal : Check.literalSet r = true)
    (inner : (Check.exprInnerAt (d+1) l (some .int)).run b = .ok (v,u))
    (bits : Check.isBv v.ty = true) :
    Nested (d+5) b (.mk (.binary .in_ l r) sp) w l u := by
  apply enclose (sites := both l r) (by noAction) (fun _ => rfl)
    (fun n => Cost.seq (costRoot n l) growsVisit)
  intro n m y z h active room body
  obtain ⟨left,right⟩ := Room.split room (costRoot n l) growsVisit
  have snap := snapshotInner h active left inner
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
  exact ⟨((Slots.step (d+1)).exprAt _ _ (child.expr fun _ => right.none growsVisit)
    snap.1 last).1,snap⟩

private theorem onLeft {kind : ExprKind}
    (quiet : ∀ {i s a}, (Check.actionCallAt i (.mk kind sp)).run s = .ok (none,a) → a = s)
    (walk : ∀ n, sitesOf (n+1) (.expr (.mk kind sp)) =
      (add .expression sp >>= fun _ => both l r n))
    (p : Nested d b l t x u)
    (children : ∀ {v z}, (Check.exprBodyAt (d+1) (.mk kind sp) w).run b = .ok (v,z) →
      ∃ a y q h, (Check.exprAt d l t).run b = .ok (y,a) ∧
        (Check.exprAt d r q).run a = .ok (h,z)) :
    Nested (d+3) b (.mk kind sp) w x u := by
  apply enclose quiet walk (fun n => Cost.seq (p.cost n) growsVisit)
  intro n m y z h active room body
  obtain ⟨_,_,_,_,first,last⟩ := children body
  obtain ⟨left,right⟩ := Room.split room (p.cost n) growsVisit
  obtain ⟨saved,recorded⟩ := p.keep h active left first
  exact ⟨((Slots.step d).exprAt _ _ (child.expr fun _ => right.none growsVisit) saved last).1,
    recorded⟩

private theorem onRight {kind : ExprKind}
    (quiet : ∀ {i s a}, (Check.actionCallAt i (.mk kind sp)).run s = .ok (none,a) → a = s)
    (walk : ∀ n, sitesOf (n+1) (.expr (.mk kind sp)) =
      (add .expression sp >>= fun _ => both l r n))
    (p : Nested d a r t x u)
    (children : ∀ {v z}, (Check.exprBodyAt (d+1) (.mk kind sp) w).run b = .ok (v,z) →
      ∃ q y h, (Check.exprAt d l q).run b = .ok (y,a) ∧
        (Check.exprAt d r t).run a = .ok (h,z)) :
    Nested (d+3) b (.mk kind sp) w x u := by
  apply enclose quiet walk (fun n => Cost.seq growsVisit (p.cost n))
  intro n m y z h active room body
  obtain ⟨_,_,_,first,last⟩ := children body
  obtain ⟨left,right⟩ := Room.split room growsVisit (p.cost n)
  have prior := ((Slots.step d).exprAt _ _ (child.expr fun _ => left.none growsVisit) h first).1
  have flag := (((Pass.step d).exprAt _ _).run (b := true) first).record.trans active
  exact p.keep prior flag right last

theorem Nested.indexed (p : Nested d b l none x u) :
    Nested (d+3) b (.mk (.index l r) sp) w x u := by
  apply onLeft (r := r) (by noAction) (fun _ => rfl) p
  intro v z body
  obtain ⟨_,_,_,_,first,_,last⟩ := indexRun body
  exact ⟨_,_,_,_,first,last⟩

theorem Nested.indexKey {k ty} (p : Nested d a r (some k) x u)
    (base : (Check.exprAt d l none).run b = .ok (v,a)) (dom : Domain ty v.ty k) :
    Nested (d+3) b (.mk (.index l r) sp) w x u := by
  apply onRight (l := l) (by noAction) (fun _ => rfl) p
  intro y z body
  obtain ⟨_,_,_,_,first,domain,last⟩ := indexRun body
  rw [base] at first
  cases first
  generalize v.ty = baseTy at dom domain
  cases dom <;> cases domain <;> exact ⟨_,_,_,base,last⟩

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

theorem Nested.endpoint {incl} (p : Nested d a e (some .int) x u)
    (pos : (e = l ∧ a = b) ∨
      (e = r ∧ ∃ y, (Check.exprAt d l (some .int)).run b = .ok (y,a))) :
    Nested (d+3) b (.mk (.range l r incl) sp) w x u := by
  rcases pos with ⟨rfl,rfl⟩ | ⟨rfl,_,base⟩
  · apply onLeft (r := r) (by noAction) (fun _ => rfl) p
    intro v z body
    obtain ⟨_,_,_,_,first,last⟩ := intervalRun body
    exact ⟨_,_,_,_,first,last⟩
  · apply onRight (l := l) (by noAction) (fun _ => rfl) p
    intro v z body
    obtain ⟨_,_,_,_,first,last⟩ := intervalRun body
    rw [base] at first
    cases first
    exact ⟨_,_,_,base,last⟩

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
      exact ih p rest ((Slots.step d).exprAt _ _ (child.expr fun _ => one.none growsVisit) h run).1
        ((((Pass.step d).exprAt _ _).run (b := true) run).record.trans active) more

theorem Nested.item {xs i j} (p : Nested d a e t x u)
    (pos : Element d b xs (tupleWants xs w) i a e t j) :
    Nested (d+3) b (.mk (.tuple xs) sp) w x u := by
  apply enclose (sites := fun n => tupleSites n xs) (by noAction) (fun _ => rfl) (elementCost pos p)
  intro n m y z h active room body
  obtain ⟨_,items,_⟩ := tupleRun body
  exact elementKeep pos p items h active room

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
