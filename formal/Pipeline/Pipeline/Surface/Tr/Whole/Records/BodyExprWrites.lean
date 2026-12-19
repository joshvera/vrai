import Pipeline.Surface.Tr.Whole.Records.BodyExprArithmetic
import Pipeline.Surface.Tr.Whole.Records.BodyExprOperands
import Pipeline.Surface.Tr.Whole.Records.BodyStmtTypes

/-! F0019, #440. Intrinsic type writes and their effective reads. Writes at
other spans preserve flattened intermediates, including ordinary fallbacks. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {b a z : St} {x : SExpr} {w : Option Check.Ty} {d : Nat} {v y : V}
  {key : String} {u : Nat} {sp : Span}

def observations (key : String) (u : Nat) (sp : Span) (s : St) :=
  (s.tyAt.get? (u,sp.lo,sp.hi),s.monoTy.get? (key,u,sp.lo,sp.hi),
   s.wantAt.get? (u,sp.lo,sp.hi),s.monoWant.get? (key,u,sp.lo,sp.hi))

/-- When recording, a successful ordinary check installs its type.
For keyed checks, a conflicting older type can remain in the slot. -/
def SlotWritten (s : St) (sp : Span) (ty : Check.Ty) : Prop :=
  s.record = true →
  if s.inMono || s.synthetic then
    ∀ k, s.within = some k →
      s.monoClash.contains (k,s.cur,sp.lo,sp.hi) = false →
      s.monoTy.get? (k,s.cur,sp.lo,sp.hi) = some ty
  else s.tyAt.get? (s.cur,sp.lo,sp.hi) = some ty

/-- Presence is enough for coercion provenance. A conflicting older
instance type is still present even when its value cannot be used. -/
def ActiveType (s : St) (sp : Span) : Prop :=
  s.record = true →
  if s.inMono || s.synthetic then
    ∀ k, s.within = some k → s.monoTy.get? (k,s.cur,sp.lo,sp.hi) ≠ none
  else s.tyAt.get? (s.cur,sp.lo,sp.hi) ≠ none

/-- Every coercion has a source type in the same table and at the same
address. The type can change by literal narrowing. -/
def CoercionsTyped (s : St) : Prop :=
  (∀ k, k ∈ s.wantAt → k ∈ s.tyAt) ∧
  (∀ k, k ∈ s.monoWant → k ∈ s.monoTy)

set_option maxHeartbeats 2000000 in
private theorem innerEffects (run : (Check.exprInnerAt (d+1) x w).run b = .ok (v,z)) :
    SlotWritten z x.sp v.ty ∧ ActiveType z x.sp ∧
    ∀ {a}, (Check.exprBodyAt d x w).run b = .ok (v,a) → CoercionsTyped a → CoercionsTyped z := by
  rw [Check.exprInnerAt] at run
  obtain ⟨raw,a,body,rest⟩ := bindRun run
  clear run
  have transfer : SlotWritten z x.sp v.ty ∧ ActiveType z x.sp ∧
      (CoercionsTyped a → CoercionsTyped z) := by
    clear body
    dsimp only at rest
    cases recOn : a.record <;> cases inst : a.inMono <;> cases syn : a.synthetic
    all_goals
      repeat' first
        | split at rest
        | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
            Check.unit,pure_bind,recOn,inst,syn,Bool.false_and,Bool.true_and,Bool.false_or,
            Bool.true_or,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at rest
    all_goals first | contradiction | cases rest
    all_goals refine ⟨?_,?_,?_⟩
    all_goals first
      | exact fun h => h
      | solve
        | rintro ⟨plain,keyed⟩
          constructor
          · first | exact plain | exact fun k m => Std.HashMap.mem_insert.mpr (.inr (plain k m))
          · first | exact keyed | exact fun k m => Std.HashMap.mem_insert.mpr (.inr (keyed k m))
      | solve
        | simp_all only [ActiveType,Bool.false_eq_true,Bool.false_or,Bool.true_or,↓reduceIte,
            Option.some.injEq,forall_eq',true_implies,false_implies]
          all_goals simp_all [Std.HashMap.get?_eq_getElem?]
      | simp_all [SlotWritten,Std.HashMap.get?_eq_getElem?,bne]
  refine ⟨transfer.1,transfer.2.1,?_⟩
  intro state same
  rw [body] at same
  cases same
  exact transfer.2.2

/-- Read the state immediately after exprInnerAt, before expectedV.
In synthetic mode the checker skips even the ordinary typed log. -/
theorem innerSlot (run : (Check.exprInnerAt (d+1) x w).run b = .ok (v,z)) :
    SlotWritten z x.sp v.ty := (innerEffects run).1

/-- A conflicting instance can retain its older type. The scan still
finds an occupied slot even before ruling out site conflicts. -/
theorem innerActive (run : (Check.exprInnerAt (d+1) x w).run b = .ok (v,z)) :
    ActiveType z x.sp := (innerEffects run).2.1

set_option maxHeartbeats 1500000 in
theorem CoercionsTyped.expected (previous : CoercionsTyped b) (active : ActiveType b x.sp)
    (run : (Check.expectedV x v w).run b = .ok (y,z)) : CoercionsTyped z := by
  cases w with
  | none => cases run; exact previous
  | some t =>
    have ok := (expectedResult run).1 t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      clear run
      repeat' first | cases final | split at final
    all_goals try exact previous
    all_goals
      obtain ⟨plain,keyed⟩ := previous
      constructor
      all_goals try exact plain
      all_goals try exact keyed
      all_goals
        intro k mem
        simp only [Std.HashMap.mem_insert,Std.HashMap.mem_insertIfNew,beq_iff_eq] at mem ⊢
        first
        | exact .inr (plain _ mem)
        | exact .inr (keyed _ mem)
        | rcases mem with rfl | old
          · simp_all [ActiveType,Std.HashMap.get?_eq_getElem?]
          · first | exact plain _ old | exact keyed _ old

theorem CoercionsTyped.inner (body : (Check.exprBodyAt d x w).run b = .ok (v,a))
    (run : (Check.exprInnerAt (d+1) x w).run b = .ok (v,z)) (h : CoercionsTyped a) :
    CoercionsTyped z ∧ ActiveType z x.sp :=
  ⟨(innerEffects run).2.2 body h,(innerEffects run).2.1⟩

theorem Trace.coercions (trace : Trace d b x w v a y z)
    (h : CoercionsTyped a) : CoercionsTyped z := by
  obtain ⟨_,inner,expected,_⟩ := trace.continuation
  obtain ⟨typed,active⟩ := h.inner trace.body inner
  exact typed.expected active expected

theorem CoercionsTyped.absent {c : Cx} (typed : CoercionsTyped c.st)
    (empty : c.tyAtRec u sp = none) : c.wantAtRec u sp = none := by
  simp only [Cx.tyAtRec,Std.HashMap.get?_eq_getElem?,Option.orElse] at empty
  split at empty
  · contradiction
  rename_i keyed
  have noKey := mt (typed.2 (c.key,u,sp.lo,sp.hi)) (by simpa using keyed)
  have noPlain := mt (typed.1 (u,sp.lo,sp.hi)) (by simpa using empty)
  simp [Cx.wantAtRec,Std.HashMap.get?_eq_getElem?,noKey,noPlain]

/-- In the literal-set membership branch, the probe either stops with
a bit vector or applies expectedV to the same recorded operand. -/
theorem CoercionsTyped.literalProbe
    (body : (Check.exprBodyAt d x (some .int)).run b = .ok (v,a))
    (inner : (Check.exprInnerAt (d+1) x (some .int)).run b = .ok (v,z))
    (h : CoercionsTyped a) {t : St} {elem : Check.Ty}
    (probe : ((if Check.isBv v.ty then pure v.ty else do
      let _ ← Check.expectedV x v (some .int)
      pure Check.Ty.int : Check.M Check.Ty)).run z = .ok (elem,t)) :
    CoercionsTyped t := by
  obtain ⟨typed,active⟩ := h.inner body inner
  split at probe
  · cases probe; exact typed
  · obtain ⟨_,_,check,last⟩ := bindRun probe
    cases last
    exact typed.expected active check

variable {c : Cx} {ty : Check.Ty}

theorem siteNoClash (site : BodyLimits.site c sp = .ok ()) :
    c.st.monoClash.contains (c.key,c.unit,sp.lo,sp.hi) = false := by
  cases clash : c.st.monoClash.contains (c.key,c.unit,sp.lo,sp.hi)
  · rfl
  unfold BodyLimits.site at site
  cases h : BodyLimits.typeSite c sp .expression <;>
    cases k : BodyLimits.typeSite c sp .coercion <;>
    simp only [h,k,clash,↓reduceIte,Bind.bind,Except.bind,BodyLimits.stop] at site <;> contradiction

/-- The history still needed between the inner write and the final read.
Track the active table, the persistence of conflicts and the possible
in-place narrowing to Nat. The intrinsic result is not a premise. -/
def TypeAt (c : Cx) (sp : Span) (s : St) : Prop :=
  ((s.inMono || s.synthetic) = true →
    s.monoClash.contains (c.key,c.unit,sp.lo,sp.hi) = true →
      c.st.monoClash.contains (c.key,c.unit,sp.lo,sp.hi) = true) ∧
  ∀ t, (if s.inMono || s.synthetic then s.monoTy.get? (c.key,c.unit,sp.lo,sp.hi)
          else s.tyAt.get? (c.unit,sp.lo,sp.hi)) = some t →
    c.tyAtRec c.unit sp = some t ∨
    (Check.narrowsToNat t .nat = true ∧ c.tyAtRec c.unit sp = some .nat)

section
open BodyStmt.TypeWrite (slot Clean)

/-- The slot after the last write at this occurrence. The active key
comes from the visit, including when the expression bypasses expectedV. -/
def RetainedSlot (c : Cx) (s : St) (sp : Span) : Prop :=
  ((s.inMono || s.synthetic) = true →
    s.monoClash.contains (c.key,s.cur,sp.lo,sp.hi) = false) ∧
  c.tyAtRec c.unit sp = slot s c.key sp

/-- The inner slot can survive directly (including a pairCheckedV
sibling), or the expected-value check can supply the surviving slot. -/
def ExitSlot (c : Cx) (s : St) (x : SExpr) (v : V) (w : Option Check.Ty) : Prop :=
  RetainedSlot c s x.sp ∨ ∃ y z, (Check.expectedV x v w).run s = .ok (y,z) ∧ RetainedSlot c z x.sp

private theorem intrinsicRead
    (recOn : b.record = true) (unit : b.cur = c.unit)
    (write : SlotWritten b x.sp v.ty)
    (obs : Clean b c.key x.sp ∧
    (c.tyAtRec c.unit x.sp = slot b c.key x.sp ∨
      Check.narrowsToNat v.ty .nat = true ∧ c.tyAtRec c.unit x.sp = some .nat)) :
    TypeAt c x.sp b := by
  obtain ⟨clean,read⟩ := obs
  specialize write recOn
  unfold TypeAt
  rw [← unit]
  constructor
  · intro mode bad
    rw [(clean mode).2] at bad
    contradiction
  · intro t hit
    change slot b c.key x.sp = some t at hit
    rw [unit]
    rcases read with same | narrowed
    · exact .inl (same.trans hit)
    have raw : slot b c.key x.sp = some v.ty := by
      unfold slot
      split
      · rename_i mode
        rw [ite_eq_left mode] at write
        exact write _ (clean mode).1 (clean mode).2
      · rename_i mode
        rwa [ite_eq_right mode] at write
    cases Option.some.inj (hit.symm.trans raw)
    exact .inr narrowed

set_option maxHeartbeats 1500000 in
private theorem expectedSlot {t : Check.Ty}
    (owner : b.within = some c.key)
    (ok : Check.compatible v.ty t = true)
    (run : (Check.expectedV x v (some t)).run b = .ok (y,z))
    (keep : RetainedSlot c z x.sp) :
    Clean b c.key x.sp ∧
    (c.tyAtRec c.unit x.sp = slot b c.key x.sp ∨
      Check.narrowsToNat v.ty .nat = true ∧ c.tyAtRec c.unit x.sp = some .nat) := by
  simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
  simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
  split at run <;> split at run <;> (try split at run)
  all_goals try solve | cases run
  all_goals
    obtain ⟨_,_,get,final⟩ := bindRun run
    cases get
    clear run
    repeat' first | cases final | split at final
  all_goals try exact ⟨fun mode => ⟨owner,keep.1 mode⟩,.inl keep.2⟩
  all_goals
    have lit : (Check.narrowsToNat v.ty t && (v.lit.map fun n => decide (n ≥ 0)).getD false) = true :=
      by assumption
    have narrow := (Bool.and_eq_true_iff.mp lit).1
    have target := eq_of_beq (Bool.and_eq_true_iff.mp narrow).2
    subst t
    have clean : Clean b c.key x.sp := fun mode => ⟨owner,keep.1 mode⟩
    refine ⟨clean,.inr ⟨narrow,keep.2.trans ?_⟩⟩
    unfold slot
    split
    all_goals simp_all [Clean,Std.HashMap.get?_eq_getElem?]

/-- Recover the intrinsic observation from the surviving slot. Coercions
normally write a separate destination. Only literal narrowing can change
the recorded type, and the old type then comes from the inner check. -/
theorem ExitSlot.typeAt
    (exit : ExitSlot c b x v w)
    (recording : (b.record = true ∧ b.cur = c.unit) ∧ b.within = some c.key)
    (write : SlotWritten b x.sp v.ty) : TypeAt c x.sp b := by
  obtain ⟨⟨recOn,unit⟩,owner⟩ := recording
  apply intrinsicRead recOn unit write
  rcases exit with keep | ⟨y,z,run,keep⟩
  · exact ⟨fun mode => ⟨owner,keep.1 mode⟩,.inl keep.2⟩
  cases w with
  | none =>
    cases run
    exact ⟨fun mode => ⟨owner,keep.1 mode⟩,.inl keep.2⟩
  | some t => exact expectedSlot owner ((expectedResult run).1 t rfl) run keep

end

theorem TypeAt.read (history : TypeAt c sp z)
    (recording : (z.record = true ∧ z.cur = c.unit) ∧ z.within = some c.key)
    (site : BodyLimits.site c sp = .ok ())
    (slot : SlotWritten z sp ty) :
    c.tyAtRec c.unit sp = some ty ∨
      (Check.narrowsToNat ty .nat = true ∧ c.tyAtRec c.unit sp = some .nat) := by
  obtain ⟨⟨recording,unit⟩,owner⟩ := recording
  obtain ⟨special,final⟩ := history
  apply final
  specialize slot recording
  rw [unit] at slot
  split at slot
  · rename_i mode
    have persists := special mode
    rw [ite_eq_left mode]
    apply slot c.key owner
    cases clash : z.monoClash.contains (c.key,c.unit,sp.lo,sp.hi)
    · rfl
    have := persists clash
    rw [siteNoClash site] at this
    contradiction
  · rename_i mode
    rwa [ite_eq_right mode]

theorem TypeAt.layout {st : St} (history : TypeAt c sp z)
    (recording : (z.record = true ∧ z.cur = c.unit) ∧ z.within = some c.key)
    (site : BodyLimits.site c sp = .ok ()) (slot : SlotWritten z sp ty) :
    ∃ t, c.tyAtRec c.unit sp = some t ∧
      Front.lay st Front.layDepth t = Front.lay st Front.layDepth ty := by
  rcases history.read recording site slot with read | ⟨can,read⟩
  · exact ⟨_,read,rfl⟩
  refine ⟨_,read,?_⟩
  cases ty <;> first | contradiction | rfl

theorem TypeAt.exactType (history : TypeAt c sp z)
    (recording : (z.record = true ∧ z.cur = c.unit) ∧ z.within = some c.key)
    (site : BodyLimits.site c sp = .ok ()) (slot : SlotWritten z sp ty)
    (keep : Check.narrowsToNat ty .nat ≠ true) :
    c.tyAtRec c.unit sp = some ty := by
  rcases history.read recording site slot with read | ⟨can,_⟩
  · exact read
  exact False.elim (keep can)

private def Keeps (p : St → Prop) {α : Type} (m : Check.M α) : Prop :=
  ∀ ⦃s v z⦄, p s → m.run s = .ok (v,z) → p z

section
variable {p : St → Prop} {α β : Type}

private theorem thenKeep {m : Check.M α} {f : α → Check.M β}
    (first : Keeps p m) (rest : ∀ x, Keeps p (f x)) : Keeps p (m >>= f) := by
  intro s v z h run
  obtain ⟨x,m,pre,post⟩ := bindRun run
  exact rest x (first h pre) post

private theorem readKeep {f : St → Check.M α}
    (rest : ∀ s, p s → Keeps p (f s)) : Keeps p (get >>= f) := by
  intro s v z h run
  exact rest s h h run

private theorem setKeep {s} (h : p s) : Keeps p (set s) := by
  intro b v z _ run
  cases run; exact h

private theorem retKeep {v : α} : Keeps p (pure v) := by
  intro b u z h run
  cases run; exact h

private theorem unitKeep : Keeps p Check.unit := by
  intro b u z h run
  cases run; exact h

private theorem modifyKeep {f : St → St} (h : ∀ s, p s → p (f s)) :
    Keeps p (modify f) := by
  intro b v z hs run
  cases run; exact h b hs

private theorem badKeep {sp msg} : Keeps p (Check.bad sp msg) := by
  intro b u z _ run
  contradiction

private theorem expectKeep {t w sp} : Keeps p (Check.expectTy t w sp) := by
  intro b v z hs run
  unfold Check.expectTy at run
  split at run
  · cases run; exact hs
  · obtain ⟨_,_,_,rest⟩ := bindRun run
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

private theorem errKeep {sp msg} : Keeps p (Check.err (α := α) sp msg) := by
  intro b u z _ run
  contradiction

end

/-- A new effective destination comes from this expected-value check.
Reading the state twice with the same key also covers insertIfNew,
where an older specialized entry can win over an ordinary write. -/
theorem changedWant {c : Cx} {dst : Check.Ty}
    (run : (Check.expectedV x v w).run b = .ok (y,z))
    (old : ({ c with st := b } : Cx).wantAtRec c.unit sp ≠ some dst)
    (hit : ({ c with st := z } : Cx).wantAtRec c.unit sp = some dst) :
    w = some dst ∧ Check.compatible v.ty dst = true ∧ Check.needsCoerce v.ty dst = true := by
  cases w with
  | none => cases run; contradiction
  | some t =>
    have ok := (expectedResult run).1 t rfl
    let p := fun (s : St) => ({ c with st := s } : Cx).wantAtRec c.unit sp = some dst →
      some t = some dst ∧ Check.compatible v.ty dst = true ∧ Check.needsCoerce v.ty dst = true
    suffices Keeps p (Check.expectedV x v (some t)) from this (fun h => (old h).elim) run hit
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    repeat' first | with_reducible exact retKeep
                  | with_reducible exact errKeep
                  | with_reducible exact unitKeep
                  | with_reducible apply readKeep; intro s hs
                  | with_reducible apply setKeep
                  | with_reducible refine thenKeep ?_ fun _ => ?_
                  | with_reducible exact expectKeep
                  | with_reducible exact badKeep
                  | with_reducible apply modifyKeep; intro s hs
                  | dsimp only
                  | split
    all_goals try exact hs
    all_goals
      simp only [p,Cx.wantAtRec,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,
        Std.HashMap.getElem?_insertIfNew] at hs ⊢
      split <;> try exact hs
      all_goals
        simp only [Option.orElse] at hs ⊢
        split at hs <;> simp_all <;> rintro rfl <;> exact ⟨by assumption,by assumption⟩

def NoWant (c : Cx) (sp : Span) (s : St) : Prop :=
  ({ c with st := s } : Cx).wantAtRec c.unit sp = none

/-- The inner wrapper never writes a destination. The expected-value
wrapper cannot install a Bool destination, even at this very span. -/
theorem Trace.boolVacant {c : Cx} (trace : Trace d b x (some .bool) v a y z)
    (body : NoWant c sp a) : NoWant c sp z := by
  obtain ⟨m,inner,expected,_⟩ := trace.continuation
  have mid : NoWant c sp m := by
    rw [Check.exprInnerAt,StateT.run_bind,trace.body,BodyHistory.okBind] at inner
    suffices ∀ {f : Check.M V}, Keeps (NoWant c sp) f →
        f.run a = .ok (v,m) → NoWant c sp m by
      refine this ?_ inner
      repeat' first | with_reducible exact retKeep
                    | with_reducible exact errKeep
                    | with_reducible exact unitKeep
                    | with_reducible apply readKeep; intro s hs
                    | with_reducible apply setKeep
                    | with_reducible refine thenKeep ?_ fun _ => ?_
                    | dsimp only
                    | split
      all_goals exact hs
    exact fun keep run => keep body run
  unfold NoWant at mid ⊢
  cases hit : ({ c with st := z } : Cx).wantAtRec c.unit sp with
  | none => rfl
  | some dst =>
    obtain ⟨eq,_,need⟩ := changedWant expected (by rw [mid]; simp) hit
    cases eq
    have never (t : Check.Ty) : Check.needsCoerce t .bool = false := by cases t <;> rfl
    rw [never] at need
    contradiction

/-- The only checks executed by the flattened Boolean loop are its
first operand and each right operand after the preceding prefix. -/
inductive BoolOperand (op : BinaryOp) (d : Nat) (b : St) : SExpr → St → SExpr → Prop where
  | first {e} (atomic : op = .implies ∨ ∀ l r sp, e ≠ _root_.Surface.Expr.mk (.binary op l r) sp) :
      BoolOperand op d b e b e
  | left {l r s a e} (pos : BoolOperand op d b l a e) :
      BoolOperand op d b (.mk (.binary op l r) s) a e
  | right {l r s i a} (prev : Spine op d i b l a) :
      BoolOperand op d b (.mk (.binary op l r) s) a r

def BoolBodies (c : Cx) (sp : Span) (op : BinaryOp) (d : Nat) (b : St) (x : SExpr) : Prop :=
  ∀ {s e i raw a v z}, BoolOperand op d b x s e → d = i+2 →
    Trace i s e (some .bool) raw a v z → NoWant c sp s → NoWant c sp a

theorem Spine.vacant {op j} (tree : Spine op d j b x z) (start : NoWant c sp b)
    (bodies : BoolBodies c sp op d b x) : NoWant c sp z := by
  induction tree with
  | leaf atomic run =>
    obtain ⟨_,_,_,depth,trace⟩ := traceExpr run
    exact trace.boolVacant (bodies (.first atomic) depth trace start)
  | branch _ left right ih =>
    have prior := ih start (fun pos => bodies (.left pos))
    obtain ⟨_,_,_,depth,trace⟩ := traceExpr right
    exact trace.boolVacant (bodies (.right left) depth trace prior)

set_option maxHeartbeats 1000000 in
/-- From the state immediately after the intrinsic body, the only raw
type or coercion slots either wrapper can change belong to this expression.
The caller can observe any instance key, including an ordinary fallback. -/
theorem Trace.otherSite (trace : Trace d b x w v a y z)
    (ne : (a.cur,x.sp.lo,x.sp.hi) ≠ (u,sp.lo,sp.hi)) :
    observations key u sp z = observations key u sp a := by
  obtain ⟨m,inner,expected,_⟩ := trace.continuation
  rw [Check.exprInnerAt,StateT.run_bind,trace.body,BodyHistory.okBind] at inner
  let p := fun (s : St) => (s.cur,x.sp.lo,x.sp.hi) ≠ (u,sp.lo,sp.hi) ∧
    observations key u sp s = observations key u sp a
  have both {f g : Check.M V} (first : Keeps p f) (second : Keeps p g)
      (h : f.run a = .ok (v,m)) (j : g.run m = .ok (y,z)) :
      observations key u sp z = observations key u sp a :=
    (second (first ⟨ne,rfl⟩ h) j).2
  refine both ?record ?meet inner expected
  case' meet =>
    cases w
    · exact retKeep
    have ok := trace.accepts _ rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  all_goals
    repeat' first | with_reducible exact retKeep
                  | with_reducible exact errKeep
                  | with_reducible exact unitKeep
                  | with_reducible apply readKeep; intro s hs
                  | with_reducible apply setKeep
                  | with_reducible refine thenKeep ?_ fun _ => ?_
                  | with_reducible exact expectKeep
                  | with_reducible exact badKeep
                  | with_reducible apply modifyKeep; intro s hs
                  | dsimp only
                  | split
    all_goals
      have other (k : String) : (k,s.cur,x.sp.lo,x.sp.hi) ≠ (key,u,sp.lo,sp.hi) :=
        fun eq => hs.1 (Prod.mk.inj eq).2
      refine ⟨hs.1,Eq.trans ?_ hs.2⟩
      simp only [observations,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,
        Std.HashMap.getElem?_insertIfNew,beq_iff_eq,hs.1,other,false_and,↓reduceIte]

variable {op : BinaryOp} {t : Check.Ty} {j : Nat}

/-- The checker input state at each operand of this chain. Only the
leftmost leaf and right operands go through the recording wrappers. -/
inductive ChainOperand (op : BinaryOp) (d : Nat) (t : Check.Ty) (b : St) :
    SExpr → St → SExpr → Option Check.Ty → Prop where
  | first {e} (atomic : sameLeft op e ≠ true) : ChainOperand op d t b e b e none
  | left {l r s a e w} (earlier : ChainOperand op d t b l a e w) :
      ChainOperand op d t b (.mk (.binary op l r) s) a e w
  | right {l r s i v a} (earlier : ArithSpine op d t i b l v a) :
      ChainOperand op d t b (.mk (.binary op l r) s) a r (some t)

/-- Only intrinsic operand effects and their actual occurrence keys
remain to be separated from the observed site. -/
def Apart (key : String) (u : Nat) (sp : Span) (op : BinaryOp) (d : Nat)
    (t : Check.Ty) (b : St) (x : SExpr) : Prop :=
  ∀ {s e w i raw a v z}, ChainOperand op d t b x s e w → d = i+2 →
    Trace i s e w raw a v z →
    (a.cur,e.sp.lo,e.sp.hi) ≠ (u,sp.lo,sp.hi) ∧
      observations key u sp a = observations key u sp s

theorem ArithSpine.otherSite (tree : ArithSpine op d t j b x v z)
    (apart : Apart key u sp op d t b x) :
    observations key u sp z = observations key u sp b := by
  induction tree with
  | leaf atomic run _ =>
    obtain ⟨_,_,_,depth,trace⟩ := traceExpr run
    obtain ⟨different,unchanged⟩ := apart (.first atomic) depth trace
    exact (trace.otherSite different).trans unchanged
  | branch left right _ _ ih =>
    have prior := ih fun pos => apart (.left pos)
    obtain ⟨_,_,_,depth,trace⟩ := traceExpr right
    obtain ⟨different,unchanged⟩ := apart (.right left) depth trace
    exact (trace.otherSite different).trans (unchanged.trans prior)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
