import Pipeline.Surface.Tr.Whole.Records.BodyCallRecorded

/-! F0019, #440. Let recordings in the separate Result checker loop.
Only a propagating let omits the outer RHS visit. Its pattern is
always a single path, so destructuring never needs that recording. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open _root_.Surface.Check (St M V)
open BodyLimits.Occurrence
open BodyLayout (BindingKnown bindingKnown)
variable {s t z : St} {q : Block} {sp : Span} {k : Focus} {n : Nat}
  {e tail : SExpr} {ss before after : List SStmt} {stmt : SStmt}
  {ret failure : Check.Ty} {v : V} {pat : Pattern} {ann : BodyStmt.Ann}

private def resultLoop (failure ret : Check.Ty) (ss : List SStmt) (tail : SExpr) : M V := do
  for stmt in ss do Check.resultStmt failure stmt
  Check.expr tail (some ret)

private theorem loopCons (run : (resultLoop failure ret (stmt :: ss) tail).run s = .ok (v,z)) :
    ∃ a, (Check.resultStmt failure stmt).run s = .ok ((),a) ∧
      (resultLoop failure ret ss tail).run a = .ok (v,z) := by
  unfold resultLoop at *
  rw [List.forIn_cons,bind_assoc,bind_assoc] at run
  obtain ⟨⟨⟩,a,head,next⟩ := bindRun run
  exact ⟨a,head,by simpa only [pure_bind] using next⟩

private theorem resultSafe (good : Good k stmt) : Safe k (Check.resultStmt failure stmt) := by
  have h := step checkDepth
  unfold Check.resultStmt
  checker_slots

private theorem resultEffect : Pass.Safe (Check.resultStmt failure stmt) := by
  have step := Pass.step checkDepth
  unfold Check.resultStmt
  checker_effect

private theorem afterLoop (run : (resultLoop failure ret ss tail).run s = .ok (v,z))
    (apart : Apart k.key.span (suffixSites n ss tail)) (h : State k s) : State k z := by
  induction ss generalizing s with
  | nil =>
    simp only [resultLoop,List.forIn_nil,pure_bind] at run
    rw [suffixNil] at apart
    exact (Safe.expr _ _ (child.expr fun _ => apart) h run).1
  | cons _ _ ih =>
    rw [suffixCons] at apart
    obtain ⟨first,rest⟩ := apart.seq growsStmt growsSuffix
    obtain ⟨_,head,next⟩ := loopCons run
    exact ih next rest (resultSafe (child.stmt fun _ => first) h head).1

private theorem letCost :
    Cost e.sp (suffixSites n (before ++ .let_ pat ann e sp :: after) tail) 1 := by
  induction before with
  | nil =>
    rw [List.nil_append,suffixCons,statements]
    exact Cost.seq (Cost.seq growsVisit
      (Cost.seq (growsOpt fun _ => growsVisit) (costRoot _ _))) growsSuffix
  | cons _ _ ih =>
    rw [List.cons_append,suffixCons]
    exact Cost.seq growsStmt ih

/-- The propagation branch binds a single name directly. Any other
binding has a post-expectedV slot at the full checker depth. -/
private theorem resultLet
    (run : (resultLoop failure ret (before ++ .let_ pat ann e sp :: after) tail).run s =
      .ok (v,z)) :
    BindingKnown pat ∧ ((BodyLimits.simple pat).isNone = true →
      ∃ u, ∀ mode, State (focus mode e.sp) s → s.record = true →
        Room e.sp (suffixSites n (before ++ .let_ pat ann e sp :: after) tail) 1 →
        State (save (focus mode e.sp) u) z ∧ Recorded (focus mode e.sp) e u) := by
  induction before generalizing s with
  | nil =>
    simp only [List.nil_append] at run ⊢
    obtain ⟨_,head,next⟩ := loopCons run
    unfold Check.resultStmt at head
    split at head <;> rename_i eq <;> cases eq
    · exact ⟨BindingKnown.path,fun bad => nomatch bad⟩
    · obtain ⟨_,_,read,rest⟩ := bindRun head
      obtain ⟨_,u,rhs,checked⟩ := bindRun rest
      refine ⟨bindingKnown checked,fun _ => ⟨u,?_⟩⟩
      intro mode h active room
      obtain ⟨saved,apart⟩ := letSnapshot (d := checkDepth) h active room read rhs
      have final := ((step checkDepth).letPatternAt _ _ _ saved.atNode checked).1
      exact ⟨afterLoop next apart final,saved⟩
  | cons x xs ih =>
    rw [List.cons_append] at run ⊢
    obtain ⟨_,head,next⟩ := loopCons run
    obtain ⟨known,later⟩ := ih next
    refine ⟨known,fun complex => ?_⟩
    obtain ⟨u,keep⟩ := later complex
    refine ⟨u,?_⟩
    intro mode h active room
    rw [suffixCons] at room
    obtain ⟨first,rest⟩ := room.split growsStmt letCost
    have prior := (resultSafe (child.stmt fun _ => first.none growsStmt) h head).1
    exact keep mode prior ((resultEffect.run (b := true) head).record.trans active) rest

private theorem resultShape
    (run : (resultLoop failure ret (before ++ stmt :: after) tail).run s = .ok (v,z)) :
    ∃ p a x loc, stmt = .let_ p a x loc := by
  induction before generalizing s with
  | cons _ _ ih => exact ih (loopCons run).choose_spec.2
  | nil =>
    obtain ⟨_,head,_⟩ := loopCons run
    cases stmt with
    | let_ => exact ⟨_,_,_,_,rfl⟩
    | require | requireLet => unfold Check.resultStmt at head; contradiction

theorem fromResultStmt {id site}
    (pure : q.sig.action = false) (nominal : q.sig.result = .def_ id)
    (body : q.item.body = .mk (before ++ stmt :: after) tail site)
    (has : Check.hasTryLet (before ++ stmt :: after) = true)
    (run : (checkBlock q.sig q.item).run q.start = .ok ((),z)) :
    ∃ pat ann e sp, stmt = .let_ pat ann e sp ∧ BindingKnown pat ∧
      ((BodyLimits.simple pat).isNone = true →
        ∃ u, Cost e.sp (bodySites q.item) 1 ∧ Local q e u) := by
  have checked := run
  unfold checkBlock at run
  simp only [pure,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨_,_,block,last⟩ := bindRun run
  cases last
  rw [body,nominal,Check.fnBlock,Check.resultBlock] at block
  simp only [has,↓reduceIte] at block
  obtain ⟨_,_,parts,rest⟩ := bindRun block
  split at rest <;> try contradiction
  obtain ⟨_,_,enter,loop,leave⟩ := scopeRun rest
  obtain ⟨_,_,_,_,rfl⟩ := resultShape (before := before) loop
  obtain ⟨known,recorded⟩ := resultLet (n := checkDepth-1) loop
  refine ⟨_,_,_,_,rfl,known,fun unpack => ?_⟩
  obtain ⟨u,keep⟩ := recorded unpack
  refine ⟨u,?_,?_⟩
  · rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact letCost
  intro mode k h active room finish same
  rw [checked] at same
  cases same
  rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
  have initial := (Safe.enter ((Safe.resultParts _ h parts).1) enter).1
  have active' := ((Pass.Safe.enter.run (b := true) enter).record.trans
    ((Pass.Safe.resultParts _).run (b := true) parts).record).trans active
  obtain ⟨endState,saved⟩ := keep mode initial active' room
  exact ⟨(Safe.leave endState leave).1,saved⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx roots Problem)

variable {g : Graph} {m : String} {c : ScanCx} {f : FnItem} {params : List Check.Ty}
  {rs : BodyLimits.RequestRoots c.st} {i n : Nat} {p : Problem}

theorem resultRead {id before x after y site}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (item : c.st.fnDefs.get? c.key = some (f,c.unit))
    (sig : c.st.callables.get? c.key = some (.fn params (.def_ id)))
    (body : f.body = .mk (before ++ x :: after) y site)
    (has : Check.hasTryLet (before ++ x :: after) = true) :
    ∃ pat ann e sp, x = .let_ pat ann e sp ∧ BindingKnown pat ∧
      ((BodyLimits.simple pat).isNone = true → ∃ t, BodyLimits.typed c e.sp = some t) := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  have hit : BodyHistory.signature (c.st.callables.get? c.key) =
      some ⟨params,false,.def_ id⟩ := by rw [sig]; rfl
  obtain ⟨j,q,atQ,key⟩ := BodyHistory.callableCoverage w selected hit
  have decl := BodyHistory.declarationPreservation selected atQ
  rw [key] at decl
  obtain ⟨fn,unit⟩ := Prod.mk.inj (Option.some.inj (decl.item.symm.trans item))
  have same := Option.some.inj (decl.callable.symm.trans hit)
  obtain ⟨z,checked⟩ := atQ.checked
  have pure : q.sig.action = false := congrArg BodyHistory.Signature.action same
  simp only [pure,Bool.false_eq_true,↓reduceIte] at checked
  obtain ⟨v,fnRun⟩ := checked
  have run : (BodyHistory.checkBlock q.sig q.item).run q.start = .ok ((),z) := by
    simp only [BodyHistory.checkBlock,pure,Bool.false_eq_true,↓reduceIte,StateT.run_bind,fnRun]
    rfl
  obtain ⟨pat,ann,e,sp,eq,known,recorded⟩ :=
    BodyHistory.Slots.fromResultStmt (q := q) (id := id) (before := before)
      pure (congrArg BodyHistory.Signature.result same)
      ((congrArg FnItem.body fn).trans body) has run
  refine ⟨pat,ann,e,sp,eq,known,fun unpack => ?_⟩
  obtain ⟨u,cost,localRun⟩ := recorded unpack
  have keep := BodyHistory.Slots.committed selected atQ cost localRun
  have stable := keep.survives (c := c.toCx) rfl (keep.unit.trans unit).symm key.symm
  obtain ⟨_,_,_,_,record,expr⟩ := keep.typed
  obtain ⟨_,read,_⟩ := BodyStmt.TypeWrite.agreement expr record stable
  exact ⟨_,read⟩

/-- A missing record in a pure callable must be inside a child visit.
This includes Result functions even before the first propagating let. -/
theorem noPureFrontier {result block}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (item : c.st.fnDefs.get? c.key = some (f,c.unit))
    (sig : c.st.callables.get? c.key = some (.fn params result))
    (body : f.body = block) :
    ¬ Frontier p i (.job c n (.block false block)) := by
  intro more
  obtain ⟨id,_,_,_,rfl,shape,has⟩ := pureFrontier hc selected item sig body more
  cases more with
  | statement _ _ plan issue _ _ =>
    rw [body] at shape
    cases shape
    obtain ⟨_,_,_,_,rfl,known,read⟩ := resultRead hc selected item sig body has
    cases plan with
    | rejected => exact nomatch issue.2
    | let_ _ _ operand =>
      cases operand with
      | plain =>
        obtain ⟨unpack,miss,_⟩ := Requirements.unpackMissing known issue
        obtain ⟨_,hit⟩ := read unpack
        exact nomatch miss.symm.trans hit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
