import Pipeline.Surface.Tr.Whole.Records.BodyEndpointFold
import Pipeline.Surface.Tr.Whole.Records.BodyExprCoercion

/-! F0019, #440. A left accumulator has an expression occurrence but no
checker wrapper. Protect its slot across the operand visits, pair joins,
and the intrinsic and expected writes at the outer expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory BodyHistory.Slots Operand
open _root_.Surface.Check (St V)
open StatementSlot (Slice Spine Pieces)
open BodyLimits (ScanCx)
local notation "walk" => BodyLimits.Occurrence.visit

variable {op : BinaryOp} {l r x y e : Expr} {s t : Span} {b a z : St}
  {d i n : Nat} {v : V} {w : Option Check.Ty} {c : ScanCx} {g : Graph} {m : String}

/-- Preserve either physical address, independently of the active
owner. The ordinary table is also consulted in a specialized body. -/
structure Skipped (e : Expr) (t : Span) (b z : St) : Prop where
  cost : ∀ n, Cost t (walk n (.expr e)) 1
  keep : ∀ {k : Focus} {n}, k.key.span = t →
    Room t (walk n (.expr e)) 1 → State k b → State k z

theorem Skipped.under {p q} (skip : Skipped x t p q) (part : Slice b z e p q x) :
    Skipped e t b z := by
  obtain ⟨cost,_,lift⟩ := part.lift (y := .mk .hole t) skip.cost
  refine ⟨cost,?_⟩
  intro k n eq room start
  obtain ⟨⟨_,inside⟩,keep⟩ := lift n room
  obtain ⟨pre,post⟩ := keep eq
  exact post (skip.keep eq inside (pre start))

theorem Accumulator.same (h : Accumulator op l t) : BodyExpr.sameLeft op l = true := by
  cases h <;> cases op <;> rfl

/-- In a flattened arithmetic tree the first leaf cannot itself be
an accumulator. Use the actual interval before each right operand. -/
theorem Accumulator.spine (h : Accumulator op e t) (tree : Spine True op d i b e z)
    (valid : Index.State (Index.extent b) b) : Skipped e t b z := by
  induction h generalizing i z with
  | @here left right sp =>
    cases tree with
    | atom stop => exact False.elim (stop trivial _ _ _ rfl)
    | step _ prev run good =>
      refine ⟨fun n => costRoot n (.mk (.binary op left right) sp),?_⟩
      intro k n eq room start
      have kids : Good k left ∧ Good k right :=
        children (e := .mk (.binary op left right) sp) room eq
      exact (interval run good).safe kids.2 ((intervalSpine prev.visits).safe kids.1 start)
  | earlier _ ih =>
    cases tree with
    | atom stop => exact False.elim (stop trivial _ _ _ rfl)
    | step _ prev run good =>
      exact (ih prev).under (Slice.sibling .binary valid (intervalSpine prev.visits)
        (interval run good)).1

/-- The typed fold for subtraction can check a sibling intrinsically.
The slice includes that exit and the binary result check. -/
theorem Accumulator.typed (h : Accumulator op e t)
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (run : (Check.typedChainAt (d+1) op l r w s).run b = .ok (v,z))
    (shape : e = .mk (.binary op l r) s) : Skipped e t b z := by
  induction h generalizing l r s v z with
  | @here l r s =>
    cases shape
    refine ⟨fun n => costRoot n (.mk (.binary op l r) s),?_⟩
    intro k n eq room start
    have kids : Good k l ∧ Good k r := children (e := .mk (.binary op l r) s) room eq
    exact ((Slots.step (d+1)).typedChainAt _ _ _ _ _ kids.1 kids.2 start run).1
  | @earlier l r s t prev ih =>
    cases shape
    obtain ⟨x,y,u,rfl⟩ : ∃ x y u, l = .mk (.binary op x y) u := by
      cases prev <;> exact ⟨_,_,_,rfl⟩
    obtain ⟨_,_,_,pre,part⟩ := Pieces.peel valid good run
    exact (ih pre rfl).under part

theorem Accumulator.cost (h : Accumulator op l t) (n : Nat) :
    Cost t (walk n (.expr l)) 1 := by
  induction h generalizing n with
  | here => exact costRoot n _
  | earlier prev ih =>
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ n =>
      rw [Pair.binary.walks]
      exact Cost.seq growsAdd (Cost.seq (ih n) growsVisit)

/-- The wrapper of the complete expression is visited. Its own slot
cannot be the skipped occurrence in the left operand. -/
theorem Accumulator.skipped (h : Accumulator op l t) (kind : IntegerOp op)
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (run : ValueRun d b (.mk (.binary op l r) s) w z) :
    Skipped (.mk (.binary op l r) s) t b z := by
  obtain ⟨raw,u,body,_⟩ := run.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    have inner : Skipped (.mk (.binary op l r) s) t b u := by
      cases kind with
      | sub =>
        obtain ⟨_,check⟩ := Chain.checked .sub body
        exact (Accumulator.earlier h).typed valid good check rfl
      | arithmetic arith =>
        obtain ⟨_,_,⟨stop,_⟩ | ⟨_,_,_,tree⟩⟩ := BodyExpr.arithmeticRun arith body
        · exact False.elim (stop h.same)
        exact (Accumulator.earlier h).spine (.arithmetic tree) valid
    refine ⟨inner.cost,?_⟩
    intro k n eq room start
    have pair : Pair l r (.mk (.binary op l r) s) := .binary
    have apart := (pair.enclose (x := .mk .hole t)
      (fun j => Cost.seq (h.cost j) growsVisit)).2
    exact run.finish body (inner.keep eq room start) (fun _ clash => apart n room (clash.trans eq))

variable {lo hi : Expr} {inc dec : Bool} {low high key : String}

/-- The bound may be inserted or reused. Neither recording operation
alters a type slot preserved by the operand checker. -/
theorem Skipped.bound (run : (Check.boundConstAt (d+1) e dec).run b = .ok (key,z))
    (through : ∀ {a v}, (Check.exprAt d e (some .int)).run (NamedDispatch.boundStart b) =
      .ok (v,a) → Skipped e t (NamedDispatch.boundStart b) a) :
    Skipped e t b z := by
  obtain ⟨_,_,expr,⟨_,write⟩,_⟩ := NamedDispatch.boundVisit run
  have skip := through expr
  refine ⟨skip.cost,?_⟩
  intro k n eq room start
  have last := skip.keep eq room (by apply State.plain start <;> rfl)
  unfold Check.recordBound at write
  dsimp only at write
  repeat' first | split at write | contradiction |
    (cases write; apply State.plain last <;> rfl)

theorem Accumulator.bound (h : Accumulator op l t) (kind : IntegerOp op)
    (valid : Index.State (Index.extent b) b)
    (run : (Check.boundConstAt (d+1) (.mk (.binary op l r) s) dec).run b = .ok (key,z)) :
    Skipped (.mk (.binary op l r) s) t b z := by
  refine Skipped.bound run ?_
  intro a v expr
  obtain ⟨_,value⟩ := ValueRun.full expr
  refine h.skipped kind ?_ (Index.Good.some (Index.Nominal.scalar trivial)) value
  cases valid
  constructor <;> first | assumption | exact Index.Good.fresh

/-- The endpoint check occurs inside a type visit. Count the same
source address through the other endpoint in syntax order. -/
structure SkippedType (te : TypeExpr) (t : Span) (b z : St) : Prop where
  cost : ∀ n, Cost t (walk n (.ty te)) 1
  keep : ∀ {k : Focus} {n}, k.key.span = t →
    Room t (walk n (.ty te)) 1 → State k b → State k z

theorem Skipped.lower (h : Skipped lo t b a)
    (right : (Check.boundConstAt d hi (!inc)).run a = .ok (high,z)) :
    SkippedType (.mk (.range lo hi inc) s) t b z := by
  constructor
  · rintro (_|n)
    · intro _ _ bad; contradiction
    rw [BodyLimits.Occurrence.visit]
    exact Cost.seq (h.cost n) growsVisit
  rintro k (_|n) eq room start
  · obtain ⟨_,_,bad,_⟩ := room; contradiction
  rw [BodyLimits.Occurrence.visit] at room
  obtain ⟨left,away⟩ := room.split (h.cost n) growsVisit
  rw [← eq] at away
  have free : Good k hi := child.expr fun _ => away.none growsVisit
  exact ((Slots.step _).boundConstAt _ _ free (h.keep eq left start) right).1

theorem Skipped.upper (h : Skipped hi t a z)
    (left : (Check.boundConstAt d lo false).run b = .ok (low,a)) :
    SkippedType (.mk (.range lo hi inc) s) t b z := by
  constructor
  · rintro (_|n)
    · intro _ _ bad; contradiction
    rw [BodyLimits.Occurrence.visit]
    exact Cost.seq growsVisit (h.cost n)
  rintro k (_|n) eq room start
  · obtain ⟨_,_,bad,_⟩ := room; contradiction
  rw [BodyLimits.Occurrence.visit] at room
  obtain ⟨away,right⟩ := room.split growsVisit (h.cost n)
  rw [← eq] at away
  have free : Good k lo := child.expr fun _ => away.none growsVisit
  exact h.keep eq right ((Slots.step _).boundConstAt _ _ free start left).1

theorem Accumulator.range (h : Accumulator op l t) (kind : IntegerOp op)
    (valid : Index.State (Index.extent b) b)
    (side : Expr.mk (.binary op l r) s ∈ [lo,hi])
    (run : (Check.tyAt (d+2) (.mk (.range lo hi inc) p)).run b = .ok (.range low high,z)) :
    SkippedType (.mk (.range lo hi inc) p) t b z := by
  obtain ⟨mid,first,last⟩ := intervalWrites run
  simp only [List.mem_cons,List.not_mem_nil,or_false] at side
  rcases side with rfl | rfl
  · exact (h.bound kind valid first).lower last
  have next := ((Index.step (d+1)).boundConstAt _ _ (Index.Extent.refl _) valid first).2.1
  exact (h.bound kind next last).upper first

/-- A reusable declaration can refer to an ordinary occurrence again,
but it cannot address an instance table at its declaration home. -/
private theorem keyed {key : String} {u : Nat}
    (keep : ∀ {k : Focus}, k.key.span = t → State k b → State k z)
    (clean : b.monoClash.contains (key,u,t.lo,t.hi) = false) :
    z.monoTy.get? (key,u,t.lo,t.hi) = b.monoTy.get? (key,u,t.lo,t.hi) := by
  let k : Focus := ⟨⟨u,some key,t,b.monoTy.get? (key,u,t.lo,t.hi),none⟩,Mode.ofState b⟩
  have tables : Tables k b := Tables.inactive b (fun _ live => nomatch live.2)
  have start : State k b := ⟨tables,rfl,⟨rfl,clean⟩,.free,by intro _ eq; contradiction⟩
  exact (keep rfl start).stored.1

theorem SkippedType.keyedAt {te key u} (h : SkippedType te t b z)
    (room : Room t (walk n (.ty te)) 1)
    (clean : b.monoClash.contains (key,u,t.lo,t.hi) = false) :
    z.monoTy.get? (key,u,t.lo,t.hi) = b.monoTy.get? (key,u,t.lo,t.hi) :=
  keyed (fun eq => h.keep eq room) clean

theorem SkippedType.ordinaryAt {te u} (h : SkippedType te t b z)
    (room : Room t (walk n (.ty te)) 1)
    (tables : Tables (⟨⟨u,none,t,b.tyAt.get? (u,t.lo,t.hi),none⟩,Mode.ofState b⟩ : Focus) b) :
    z.tyAt.get? (u,t.lo,t.hi) = b.tyAt.get? (u,t.lo,t.hi) := by
  have start : State (⟨⟨u,none,t,b.tyAt.get? (u,t.lo,t.hi),none⟩,Mode.ofState b⟩ : Focus) b :=
    ⟨tables,rfl,rfl,.free,by intro _ eq; contradiction⟩
  exact (h.keep rfl room start).stored

/-- At a clean final read the first writer cannot have populated the
specialized slot, even when later visits use the same bound key. -/
theorem EndpointRun.skippedKeyed
    (run : EndpointRun c key (.mk (.binary op l r) s) d b z v)
    (kind : IntegerOp op) (h : Accumulator op l t)
    (room : Room t (walk n (.expr (.mk (.binary op l r) s))) 1)
    (ok : BodyLimits.site c t = .ok ()) :
    z.monoTy.get? (c.key,c.unit,t.lo,t.hi) = b.monoTy.get? (c.key,c.unit,t.lo,t.hi) := by
  have pre := Index.Extent.trail run.indices.1
  let p := (c.unit,t.lo,t.hi)
  cases read : c.st.monoTy.get? (c.key,c.unit,t.lo,t.hi) with
  | none =>
    have empty : z.monoTy.get? (c.key,p) = none :=
      Classical.byContradiction fun bad => run.slots (some c.key) p bad read
    exact empty.trans (Classical.byContradiction fun bad => pre.occupied (some c.key) p bad empty).symm
  | some ty =>
    have clear : ¬ TypeConflict c t .expression :=
      fun bad => (SiteLimit.conflict .expression (.inl rfl) bad).rejects ok
    simp only [TypeConflict,Std.HashMap.contains_eq_isSome_getElem?,
      ← Std.HashMap.get?_eq_getElem?,read,Option.isSome_some,↓reduceIte] at clear
    have clean : (Index.cells c.st (some c.key) p).2 = false :=
      Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr clear,BodyExpr.siteNoClash ok⟩
    have before := ((pre.types.trans run.types) _ _ clean).1
    obtain ⟨_,visit⟩ := ValueRun.full run.checked
    have skip := h.skipped kind run.valid (Index.Good.some (Index.Nominal.scalar trivial)) visit
    exact keyed (fun eq => skip.keep eq room) (Bool.or_eq_false_iff.mp before).2

/-- Absence in the two type tables suffices. Every recorded conversion
has a source type, also for an exclusive endpoint in a specialization. -/
theorem IntegerOp.Root.unwritten (hc : Check.checkModel g m true = .ok c.st)
    (plain : c.st.tyAt.get? (c.unit,t.lo,t.hi) = none)
    (mono : c.key ≠ "" → c.st.monoTy.get? (c.key,c.unit,t.lo,t.hi) = none) :
    IntegerOp.Root c t := by
  have absent : c.st.monoTy.get? (c.key,c.unit,t.lo,t.hi) = none := by
    by_cases empty : c.key = ""
    · obtain ⟨hist⟩ := checkedHistory hc
      rw [empty]
      exact (Slots.emptyKey hist c.unit t).1
    exact mono empty
  have missing : c.tyAtRec c.unit t = none := by rw [Cx.tyAtRec,absent,plain]; rfl
  exact fun _ => .inr ⟨missing,(BodyExpr.Coercion.checked hc).absent missing⟩

/-- At the range exit, initial absence of the two physical types
already excludes an effective conversion. No mark premise is needed. -/
theorem SkippedType.absent {te ty} {cx : Cx} (h : SkippedType te t b cx.st)
    (run : (Check.tyAt d te).run b = .ok (ty,cx.st))
    (room : Room t (walk n (.ty te)) 1)
    (start : State (⟨⟨cx.unit,none,t,none,none⟩,Mode.ofState b⟩ : Focus) b)
    (mono : b.monoTy.get? (cx.key,cx.unit,t.lo,t.hi) = none)
    (clean : b.monoClash.contains (cx.key,cx.unit,t.lo,t.hi) = false)
    (typed : BodyExpr.CoercionsTyped b) :
    BodyLimits.typed cx t = none ∧ cx.wantAtRec cx.unit t = none := by
  have plain : cx.st.tyAt.get? (cx.unit,t.lo,t.hi) = none :=
    (h.keep rfl room start).stored
  have specific := (h.keyedAt room clean).trans mono
  have empty : cx.tyAtRec cx.unit t = none := by rw [Cx.tyAtRec,specific,plain]; rfl
  exact ⟨empty,((BodyExpr.Coercion.step d).tyAt te typed run).absent empty⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
