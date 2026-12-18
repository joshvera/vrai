import Pipeline.Surface.Tr.Whole.Records.BodyRecordStructScan
import Pipeline.Surface.Tr.Whole.Records.BodySiteFailure

/-! F0019, #440. The checker records a conversion only after an
intrinsic type write. Type and conversion lookups choose their
instance or ordinary address independently. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

-- A later nonnegative literal can replace the intrinsic type by Nat.
def ConversionSource (t : Check.Ty) : Prop :=
  t = .nat ∨ ∃ dst, Check.needsCoerce t dst = true

/-- A clean slot retains the checked pair or a later in-place
rewrite of an integer source whose destination was already Nat. -/
def ConversionPair (src dst : Check.Ty) : Prop :=
  (src = .nat ∧ dst = .nat) ∨
  (Check.needsCoerce src dst = true ∧ Check.compatible src dst = true)

theorem ConversionPair.source {src dst} (pair : ConversionPair src dst) :
    ConversionSource src :=
  pair.imp And.left fun h => ⟨dst,h.1⟩

theorem ConversionPair.compatible {src dst} (pair : ConversionPair src dst) :
    Check.compatible src dst = true := by
  rcases pair with ⟨rfl,rfl⟩ | ⟨_,ok⟩
  · rfl
  exact ok

theorem ConversionPair.narrow {src dst w} (pair : ConversionPair src dst)
    (lit : Check.narrowsToNat src w = true) : dst = .nat := by
  rcases pair with ⟨_,rfl⟩ | ⟨need,_⟩
  · rfl
  cases src <;> try contradiction
  all_goals
    rw [Check.needsCoerce.eq_def] at need
    split at need <;> first | contradiction | (cases dst <;> first | rfl | contradiction)

def CoveredWant (ty want : Option Check.Ty) (clash : Bool) : Prop :=
  want ≠ none → ∃ t, ty = some t ∧ (clash = false → ∃ dst, want = some dst ∧ ConversionPair t dst)

def ConversionSources (s : St) : Prop :=
  (∀ k, CoveredWant (s.tyAt.get? k) (s.wantAt.get? k)
    (s.typeClash.contains (.expression,none,k))) ∧
  (∀ k, CoveredWant (s.monoTy.get? k) (s.monoWant.get? k) (s.monoClash.contains k))

variable {s b z : St} {sp : Span} {c : Cx} {t : Check.Ty}

theorem nominalSource {id} : ¬ ConversionSource (.def_ id) := by
  rintro (bad | ⟨dst,bad⟩)
  · contradiction
  rw [Check.needsCoerce.eq_def] at bad
  split at bad <;> first | contradiction | (cases dst <;> contradiction)

/-- The effective read either takes a clean pair from a single
table or combines a keyed type with an ordinary destination. -/
theorem ConversionSources.pairOrCrossed {dst} (valid : ConversionSources c.st)
    (site : BodyLimits.site c sp = .ok ()) (read : c.checkTy sp = .ok t)
    (hit : c.wantAtRec c.unit sp = some dst) :
    ConversionPair t dst ∨
      (c.st.monoTy.get? (c.key,c.unit,sp.lo,sp.hi) ≠ none ∧
       c.st.monoWant.get? (c.key,c.unit,sp.lo,sp.hi) = none ∧
       c.st.tyAt.get? (c.unit,sp.lo,sp.hi) ≠ none ∧
       c.st.wantAt.get? (c.unit,sp.lo,sp.hi) ≠ none) := by
  let k := (c.unit,sp.lo,sp.hi)
  cases key : c.st.monoWant.get? (c.key,c.unit,sp.lo,sp.hi) with
  | some w =>
    obtain ⟨src,typed,allow⟩ := valid.2 (c.key,c.unit,sp.lo,sp.hi)
      (by rw [key]; simp)
    obtain ⟨_,eq,pair⟩ := allow (BodyExpr.siteNoClash site)
    simp only [Cx.checkTy,Cx.tyAtRec,typed,Option.orElse,pure,Except.pure] at read
    simp only [Cx.wantAtRec,eq,Option.orElse] at hit
    cases hit
    cases read
    exact .inl pair
  | none =>
    have ordinary : c.st.wantAt.get? k = some dst := by
      rw [Cx.wantAtRec,key] at hit
      exact hit
    have present : c.st.wantAt.get? k ≠ none := by rw [ordinary]; simp
    obtain ⟨src,typed,allow⟩ := valid.1 _ present
    by_cases miss : c.st.monoTy.get? (c.key,c.unit,sp.lo,sp.hi) = none
    · have clean : c.st.typeClash.contains (.expression,none,k) = false := by
        apply Bool.eq_false_iff.mpr
        intro clash
        apply BodyLayout.SiteLimit.rejects (.conflict .expression (.inl rfl) ?_) site
        simp only [BodyLayout.TypeConflict,Std.HashMap.contains_eq_isSome_getElem?,
          ← Std.HashMap.get?_eq_getElem?,miss,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
        exact clash
      obtain ⟨_,eq,pair⟩ := allow clean
      rw [ordinary] at eq
      cases eq
      dsimp only [k] at typed
      simp only [Cx.checkTy,Cx.tyAtRec,miss,Option.orElse,typed,pure,Except.pure] at read
      cases read
      exact .inl pair
    exact .inr ⟨miss,rfl,by rw [typed]; simp,present⟩

/-- If an ineligible type has an effective conversion, it must read
the type from the instance and the conversion from the ordinary table. -/
theorem ConversionSources.crossed (valid : ConversionSources c.st)
    (site : BodyLimits.site c sp = .ok ()) (read : c.checkTy sp = .ok t)
    (no : ¬ ConversionSource t) (hit : c.wantAtRec c.unit sp ≠ none) :
    c.st.monoTy.get? (c.key,c.unit,sp.lo,sp.hi) ≠ none ∧
    c.st.monoWant.get? (c.key,c.unit,sp.lo,sp.hi) = none ∧
    c.st.tyAt.get? (c.unit,sp.lo,sp.hi) ≠ none ∧
    c.st.wantAt.get? (c.unit,sp.lo,sp.hi) ≠ none := by
  obtain ⟨dst,want⟩ := Option.ne_none_iff_exists'.mp hit
  exact (valid.pairOrCrossed site read want).resolve_left fun pair => no pair.source

theorem Visit.nominalOverlap {st : St} {rs : BodyLimits.RequestRoots st}
    {d e w raw mid result n Γ τ id}
    (here : Visit rs d b e w raw mid result z n Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (valid : ConversionSources c.st) (ty : raw.ty = .def_ id)
    (hit : c.wantAtRec c.unit e.sp ≠ none) :
    BodyExpr.Registry.FormulaOverlap c.st c.key c.unit e.sp := by
  obtain ⟨specific,_,ordinary,_⟩ :=
    valid.crossed here.site (here.readDef selected kind ty) nominalSource hit
  exact here.typeOverlap selected kind specific ordinary

local instance : LawfulBEq Check.TypeSite where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro a; cases a <;> rfl

private theorem afterClean {table owner ty k}
    (clean : (s.afterType table owner sp ty).contains k = false) :
    s.typeClash.contains k = false := by
  cases table <;> cases owner <;> simp only [Check.St.afterType] at clean <;>
    split at clean <;> first | exact clean |
      (rw [Std.HashSet.contains_insert] at clean; exact (Bool.or_eq_false_iff.mp clean).2)

-- Writes at pattern sites and writes of destinations may extend
-- typeClash but do not change either expression type.
private theorem ordinaryClean {table owner ty}
    (h : ConversionSources s) (k) : CoveredWant (s.tyAt.get? k) (s.wantAt.get? k)
    ((s.afterType table owner sp ty).contains (.expression,none,k)) := by
  intro hit
  obtain ⟨src,typed,allow⟩ := h.1 k hit
  exact ⟨src,typed,fun clean => allow (afterClean clean)⟩

/-- The ordinary flattened-if write replaces the old type. Any
incompatible replacement makes the expression slot unusable. -/
theorem ConversionSources.joinPlain (h : ConversionSources s) :
    ConversionSources {s with
      tyAt := s.tyAt.insert (s.cur,sp.lo,sp.hi) t,
      typeClash := s.afterType .expression none sp t} := by
  refine ⟨?_,h.2⟩
  intro k hit
  obtain ⟨src,typed,allow⟩ := ordinaryClean (table := .expression) (sp := sp)
    (owner := none) (ty := t) h k hit
  dsimp only
  rw [Std.HashMap.get?_insert]
  split
  · rename_i eq
    cases eq_of_beq eq
    refine ⟨_,rfl,fun clean => ?_⟩
    have same : src = t := by
      apply Classical.byContradiction
      intro diff
      simp only [Check.St.afterType] at clean
      rw [typed,Option.any_some,ite_eq_left (bne_iff_ne.mpr diff),
        Std.HashSet.contains_insert,beq_self_eq_true,Bool.true_or] at clean
      contradiction
    exact same ▸ allow clean
  exact ⟨_,typed,allow⟩

/-- A keyed join never replaces a recorded source. -/
theorem ConversionSources.joinKeyed {key} (h : ConversionSources s) :
    ConversionSources {s with
      monoTy := s.monoTy.insertIfNew (key,s.cur,sp.lo,sp.hi) t,
      typeClash := s.afterType .expression (some key) sp t} := by
  refine ⟨ordinaryClean h,?_⟩
  intro k hit
  obtain ⟨src,typed,allow⟩ := h.2 k hit
  refine ⟨_,?_,allow⟩
  dsimp only
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew] at typed ⊢
  split
  · rename_i written
    have eq := eq_of_beq written.1
    subst k
    exact (written.2 (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [typed]; rfl))).elim
  exact typed

set_option maxHeartbeats 1500000 in
/-- The intrinsic write either agrees with the old slot, fills an
empty slot, or records a keyed conflict. It never installs a new
destination. -/
theorem ConversionSources.inner {d x w v}
    (pre : ConversionSources s)
    (body : (Check.exprBodyAt d x w).run b = .ok (v,s))
    (inner : (Check.exprInnerAt (d+1) x w).run b = .ok (v,z)) :
    ConversionSources z := by
  rw [Check.exprInnerAt,StateT.run_bind,body,BodyHistory.okBind] at inner
  clear body
  cases on : s.record <;> cases inst : s.inMono <;> cases syn : s.synthetic
  all_goals
    repeat' first
      | split at inner
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          Check.unit,pure_bind,on,inst,syn,Bool.false_and,Bool.true_and,Bool.false_or,
          Bool.true_or,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at inner
  all_goals first | contradiction | cases inner
  all_goals try exact pre
  all_goals
    first | refine ⟨pre.1,?_⟩ | refine ⟨?_,pre.2⟩
    intro k hit
    dsimp only at hit ⊢
    first
    | (guard_hyp k : Nat × Nat × Nat; obtain ⟨src,typed,allow⟩ := pre.1 k hit)
    | obtain ⟨src,typed,allow⟩ := pre.2 k hit
  all_goals try
    rw [Std.HashSet.contains_insert]
    exact ⟨_,typed,fun clean => allow (Bool.or_eq_false_iff.mp clean).2⟩
  all_goals
    rw [Std.HashMap.get?_insert]
    split
    · rename_i eq
      cases eq_of_beq eq
      simp_all only [Option.some.injEq,bne_iff_ne,reduceCtorEq,forall_eq']
      all_goals
        rename_i old _ diff
        have same : old = v.ty := Classical.byContradiction diff
        exact ⟨_,rfl,same ▸ allow⟩
    exact ⟨_,typed,allow⟩

theorem ConversionSources.typed (h : ConversionSources s) : BodyExpr.CoercionsTyped s := by
  constructor
  · intro k mem
    obtain ⟨_,eq,_⟩ := h.1 k (by simpa using mem)
    exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.HashMap.get?_eq_getElem?,eq]; rfl)
  · intro k mem
    obtain ⟨_,eq,_⟩ := h.2 k (by simpa using mem)
    exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.HashMap.get?_eq_getElem?,eq]; rfl)

private theorem narrowed {src w} {ty want : Option Check.Ty} {clash}
    (prev : CoveredWant ty want clash) (hit : want ≠ none)
    (read : clash = false → ty = some src) (lit : Check.narrowsToNat src w = true)
    (clean : clash = false) : ∃ dst, want = some dst ∧ ConversionPair .nat dst := by
  obtain ⟨_,typed,allow⟩ := prev hit
  rw [read clean] at typed
  cases typed
  obtain ⟨dst,eq,pair⟩ := allow clean
  cases pair.narrow lit
  exact ⟨_,eq,.inl ⟨rfl,rfl⟩⟩

private theorem narrowPlain {log w}
    (h : ConversionSources s) (read : s.tyAt.get? (s.cur,sp.lo,sp.hi) = some t)
    (lit : Check.narrowsToNat t w = true) : ConversionSources {s with
      typed := log, tyAt := s.tyAt.insert (s.cur,sp.lo,sp.hi) .nat,
      typeClash := s.afterType .expression none sp t} := by
  refine ⟨?_,h.2⟩
  intro k hit
  dsimp only
  rw [Std.HashMap.get?_insert]
  split
  · rename_i eq
    cases eq_of_beq eq
    exact ⟨_,rfl,narrowed (ordinaryClean h _) hit (fun _ => read) lit⟩
  exact ordinaryClean h _ hit

private theorem narrowKeyed {key w}
    (h : ConversionSources s)
    (read : s.monoClash.contains (key,s.cur,sp.lo,sp.hi) = false →
      s.monoTy.get? (key,s.cur,sp.lo,sp.hi) = some t)
    (lit : Check.narrowsToNat t w = true) : ConversionSources {s with
      monoTy := s.monoTy.insert (key,s.cur,sp.lo,sp.hi) .nat,
      typeClash := s.afterType .expression (some key) sp t} := by
  refine ⟨ordinaryClean h,?_⟩
  intro k hit
  dsimp only
  rw [Std.HashMap.get?_insert]
  split
  · rename_i eq
    cases eq_of_beq eq
    exact ⟨_,rfl,narrowed (h.2 _) hit read lit⟩
  exact h.2 k hit

private theorem meetPlain {src} (h : ConversionSources s)
    (needed : Check.needsCoerce src t = true) (ok : Check.compatible src t = true)
    (read : s.tyAt.get? (s.cur,sp.lo,sp.hi) = some src) :
    ConversionSources {s with
      wantAt := s.wantAt.insert (s.cur,sp.lo,sp.hi) t,
      typeClash := s.afterType .coercion none sp t} := by
  refine ⟨?_,h.2⟩
  intro k hit
  dsimp only at hit
  rw [Std.HashMap.get?_insert] at hit ⊢
  split at hit <;> rename_i branch <;> simp only [branch,↓reduceIte]
  · cases eq_of_beq branch
    exact ⟨_,read,fun _ => ⟨_,rfl,.inr ⟨needed,ok⟩⟩⟩
  exact ordinaryClean h _ hit

private theorem meetKeyed {key src} (h : ConversionSources s)
    (needed : Check.needsCoerce src t = true) (ok : Check.compatible src t = true)
    (present : s.monoTy.get? (key,s.cur,sp.lo,sp.hi) ≠ none)
    (read : s.monoClash.contains (key,s.cur,sp.lo,sp.hi) = false →
      s.monoTy.get? (key,s.cur,sp.lo,sp.hi) = some src) :
    ConversionSources {s with
      monoWant := s.monoWant.insertIfNew (key,s.cur,sp.lo,sp.hi) t,
      typeClash := s.afterType .coercion (some key) sp t} := by
  refine ⟨ordinaryClean h,?_⟩
  intro k hit
  dsimp only at hit
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew] at hit ⊢
  split at hit <;> rename_i branch <;> simp only [branch,↓reduceIte]
  · cases eq_of_beq branch.1
    obtain ⟨old,eq⟩ := Option.ne_none_iff_exists'.mp present
    refine ⟨_,eq,fun clean => ?_⟩
    rw [read clean] at eq
    cases eq
    exact ⟨_,rfl,.inr ⟨needed,ok⟩⟩
  exact h.2 k hit

set_option maxHeartbeats 1500000 in
/-- A new destination requires a coercible intrinsic source. The
keyed conflict branch still has a source, even when it is unusable. -/
theorem ConversionSources.expected {e : SExpr} {x v : V} {w}
    (pre : ConversionSources s) (active : BodyExpr.ActiveType s e.sp)
    (stored : BodyExpr.SlotWritten s e.sp x.ty)
    (run : (Check.expectedV e x w).run s = .ok (v,z)) : ConversionSources z := by
  cases w with
  | none => cases run; exact pre
  | some dst =>
    have ok := (BodyExpr.expectedResult run).1 dst rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      clear run
      repeat' first | cases final | split at final
    all_goals try exact pre
    all_goals
      have on : s.record = true := by
        have off : ¬(!s.record) = true := by assumption
        simpa using off
      specialize stored on
      first
      | have mode : (s.inMono || s.synthetic) = true := by assumption
        specialize active on
        rw [ite_eq_left mode] at active stored
        first
        | exact meetKeyed (sp := e.sp) pre (by assumption) ok
            (active _ (by assumption)) (stored _ (by assumption))
        | exact narrowKeyed (sp := e.sp) (w := dst) pre (stored _ (by assumption))
            (Bool.and_eq_true_iff.mp (show (Check.narrowsToNat x.ty dst &&
              (x.lit.map fun n => decide (n ≥ 0)).getD false) = true by assumption)).1
      | have mode : ¬(s.inMono || s.synthetic) = true := by assumption
        rw [ite_eq_right mode] at stored
        first
        | exact meetPlain (sp := e.sp) pre (by assumption) ok stored
        | exact narrowPlain (sp := e.sp) (w := dst) pre stored
            (Bool.and_eq_true_iff.mp (show (Check.narrowsToNat x.ty dst &&
              (x.lit.map fun n => decide (n ≥ 0)).getD false) = true by assumption)).1

theorem ConversionSources.trace {d e w x v}
    (pre : ConversionSources s) (visit : BodyExpr.Trace d b e w x s v z) :
    ConversionSources z := by
  obtain ⟨_,inner,meet,_⟩ := visit.continuation
  exact (pre.inner visit.body inner).expected
    (pre.typed.inner visit.body inner).2 (BodyExpr.innerSlot inner) meet

/-- A pattern write can add a conflict flag, and cannot clear an
earlier expression conflict at the same span. -/
theorem ConversionSources.pattern (pre : ConversionSources s)
    (run : (Check.notePat sp t).run s = .ok ((),z)) : ConversionSources z := by
  rw [Check.notePat,StateT.run_bind,StateT.run_get,pure_bind] at run
  repeat' first | split at run | cases run
  all_goals first | exact pre | exact ⟨ordinaryClean pre,pre.2⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
