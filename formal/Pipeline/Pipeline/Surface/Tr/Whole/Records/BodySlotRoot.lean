import Pipeline.Surface.Tr.Whole.Records.BodySlotInside

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {s t z st : St} {g : Graph} {m : String} {w : History g m st}
  {xs ys : List Visit} {v : Visit} {q : Block} {sp : Span}

variable {k : Focus} {e : Expr} {d : Nat}

def Address.value (a : Address) (s : St) : Option Check.Ty :=
  match a.owner with
  | none => s.tyAt.get? (a.unit,a.span.lo,a.span.hi)
  | some o => s.monoTy.get? (o,a.unit,a.span.lo,a.span.hi)

def Clear (k : Focus) (s : St) :=
  ∀ o, k.key.owner = some o →
    s.monoClash.contains (o,k.key.unit,k.key.span.lo,k.key.span.hi) = false

theorem State.clear (h : State k s) : Clear k s := by
  intro o eq
  have save := h.stored
  rw [Address.stored,eq] at save
  exact save.2

theorem State.capture (h : State k s)
    (mode : Mode.ofState t = Mode.ofState s)
    (names : t.names = s.names) (consts : t.consts = s.consts)
    (structs : t.genericStructs = s.genericStructs) (types : t.genericTypes = s.genericTypes)
    (impls : t.genericImpls = s.genericImpls) (builtin : t.builtinImpls = s.builtinImpls)
    (model : t.model = s.model) (specs : t.specs = s.specs) (calls : t.callables = s.callables)
    (units : t.units = s.units) (clash : t.monoClash = s.monoClash)
    (res : reservedTables t = reservedTables s) :
    State (k.expect (k.key.value t)) t := by
  refine ⟨Tables.expect (k := k) ?_,mode.trans h.mode,?_,h.outside,h.vacant.same res⟩
  · exact ⟨names.symm ▸ h.names,consts.symm ▸ h.consts,structs.symm ▸ h.structs,
      types.symm ▸ h.types,impls.symm ▸ h.impls,builtin.symm ▸ h.builtin,
      model.symm ▸ h.model,specs.symm ▸ h.specs,calls.symm ▸ h.calls,units.symm ▸ h.files⟩
  · change (k.expect (k.key.value t)).key.stored t
    simp only [Focus.expect,Address.stored,Address.value,clash]
    cases eq : k.key.owner
    · rfl
    · exact ⟨rfl,h.clear _ eq⟩

private theorem freshMono {o} (h : State k s) (live : k.live)
    (empty : k.key.expected = none) (same : k.key.span = e.sp)
    (active : (s.inMono || s.synthetic) = true) (owner : s.within = some o) :
    s.monoTy.get? (o,s.cur,e.sp.lo,e.sp.hi) = none := by
  have eq : k.key.owner = some o := by
    rw [← live.2,← h.mode, Mode.owner]
    exact (ite_eq_left_iff.mpr fun bad => False.elim (bad active)).trans owner
  have stored := h.stored
  rw [Address.stored,eq,← live.1,← h.cur,same,empty] at stored
  exact stored.1


local macro "snapshot" h:ident : tactic =>
  `(tactic| exact State.capture $h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

set_option maxHeartbeats 1200000 in
private theorem atInner {b w v a} (h : State k s) (live : k.live)
    (empty : k.key.expected = none) (same : k.key.span = e.sp)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,s))
    (run : (Check.exprInnerAt (d+1) e w).run b = .ok (a,t)) :
    State (k.expect (k.key.value t)) t := by
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  clear body
  repeat' first
    | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
        pure_bind,Check.unit] at run
    | split at run
    | cases run
  all_goals first | snapshot h | skip
  all_goals
    have active : (s.inMono || s.synthetic) = true := by grind
    have cl := freshMono (e := e) h live empty same active (by assumption)
    exfalso; grind

set_option maxHeartbeats 1400000 in
theorem atExpected {w v a}
    (ok : ∀ t, w = some t → Check.compatible a.ty t = true)
    (h : State (k.expect (k.key.value s)) s)
    (run : (Check.expectedV e a w).run s = .ok (v,t)) :
    State (k.expect (k.key.value t)) t := by
  cases w with
  | none => cases run; exact h
  | some t' =>
    have accepted := ok t' rfl
    simp only [Check.expectedV,accepted,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,accepted,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      clear run
      repeat' first | cases final | split at final
    all_goals
      exact State.capture (k := k.expect (k.key.value s)) h
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- An operand checked by exprInnerAt alone stops before expectedV.
Save the slot at that actual boundary, including the bitvector probe. -/
theorem atIntrinsic {w v} (h : State k s) (live : k.live)
    (empty : k.key.expected = none) (same : k.key.span = e.sp)
    (room : Room e.sp (BodyLimits.Occurrence.visit d (.expr e)) 1)
    {n} (run : (Check.exprInnerAt n e w).run s = .ok (v,t)) :
    State (k.expect (k.key.value t)) t := by
  cases n with
  | zero => rw [Check.exprInnerAt] at run; contradiction
  | succ n =>
    have body := run
    rw [Check.exprInnerAt] at body
    obtain ⟨_,_,checked,_⟩ := bindRun body
    exact atInner (insideBody (children room same) h checked).1 live empty same checked run

/-- Snapshot the actual table after expectedV. The intrinsic recording
can be Int even when the stored type at this boundary is Nat. -/
theorem atExpression {w v} (h : State k s) (live : k.live)
    (empty : k.key.expected = none) (same : k.key.span = e.sp)
    (room : Room e.sp (BodyLimits.Occurrence.visit d (.expr e)) 1)
    (accepts : ∀ {b a y}, (Check.expectedV e a w).run b = .ok (v,y) →
      ∀ t, w = some t → Check.compatible a.ty t = true)
    {n} (run : (Check.exprAt n e w).run s = .ok (v,t)) :
    State (k.expect (k.key.value t)) t := by
  cases n with
  | zero => rw [Check.exprAt] at run; contradiction
  | succ n =>
    rw [Check.exprAt] at run
    obtain ⟨a,m,inner,expected⟩ := bindRun run
    exact atExpected (k := k) (accepts expected) (atIntrinsic h live empty same room inner) expected

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
