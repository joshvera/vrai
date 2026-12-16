import Pipeline.Surface.Tr.LiveClock.Source

/-! Recording facts for live. Temporal references have definitions but no
resAt hit. The helper call inside the closure does have a resolution. -/

namespace Pipeline.Surface.Tr.LiveClock
open _root_.Surface TypedTLA RangeState RangeState.Clock

structure FieldRead (st : Check.St) (s : Site) (x : String) : Prop where
  base : lookupTy st s.base = some (.def_ 0)
  ty : lookupTy st s.outer = some bounds.range
  res : st.resAt.get? (0,s.base.lo,s.base.hi) = some (.local_ x)

structure Reads (st : Check.St) : Prop where
  layout : Layout st bounds 0
  settings : st.model.entries = entries "weakly_fair"
  effects : st.effects = []
  ops : st.fxOps = []
  mono : st.monoRes = ∅
  start : Found st bounds plan.firstRef plan.initFn
  move : Found st bounds plan.nextRef plan.nextFn
  initBody : InitReads (context st bounds plan.initFn) 0 plan.init
  nextBody : TickReads st bounds 0 plan.next
  fair : st.resAt.get? (0,1745,1756) = some (.fn "State::next")
  action : st.callables.get? "State::next" = some (.action [.def_ 0] (.def_ 0))
  tickName : st.resAt.get? (0,1787,1805) = none
  timesName : st.resAt.get? (0,1815,1831) = none
  tickDecl : st.fnDefs.get? "State::always_tick" = some (alwaysTick,0)
  timesDecl : st.fnDefs.get? "State::all_times" = some (allTimes,0)
  receiver : st.resAt.get? (0,1124,1125) = some (.local_ "s")
  receiverTy : st.tyAt.get? (0,1124,1125) = some (.def_ 0)
  method : st.resAt.get? (0,1126,1132) = some (.fn "State::hc_nxt")
  actual : st.resAt.get? (0,1133,1137) = some (.local_ "next")
  decl : st.fnDefs.get? "State::hc_nxt" = some (helper,0)
  signature : st.callables.get? "State::hc_nxt" = some (.fn [.def_ 0,.def_ 0] .bool)
  formal : FieldRead st lhs "next"
  rhs : TickReads st bounds 0 helperRhs
  afterStep : FieldRead st later "next"
  beforeStep : FieldRead st earlier "s"
  callTy : st.tyAt.get? (0,1124,1138) = some .bool
  changedTy : st.tyAt.get? (0,1142,1157) = some .bool
  pat : (context st bounds allTimes).patTyRec 0 ⟨1292,1293⟩ = some .int
  lo : st.tyAt.get? (0,1297,1298) = some .int
  hi : st.tyAt.get? (0,1301,1303) = some .int
  atState : FieldRead st hour "s"
  n : st.resAt.get? (0,1359,1360) = some (.local_ "n")
  nTy : st.tyAt.get? (0,1359,1360) = some .int

variable {st : Check.St} {cx : Cx} {env : TyEnv} {x v : String} {s : Site} {k : Nat}

theorem localTerm (h : Reads cx.st) (u : cx.unit = 0) (sp : Span)
    (res : cx.st.resAt.get? (0,sp.lo,sp.hi) = some (.local_ x))
    (mapping : cx.locals.lookup x = some v) (ty : env v = some .int) :
    tr (k+2) .empty env cx (varRef x sp) = .ok ⟨.int,⟨.var v,.var ty⟩⟩ := by
  have hit : cx.resAtRec 0 sp = some (.local_ x) := by
    rw [Cx.resAtRec,h.mono,res]; simp
  simp only [varRef,path,tr,h.layout.wantAt cx rfl]
  simp only [trPath,Cx.res,u,hit,Bind.bind,
    Except.bind,pure,Except.pure,mapping]
  unfold Tm.var
  split <;> rename_i he <;> rw [ty] at he
  · cases he; rfl
  · contradiction

theorem localField (h : Reads cx.st) (u : cx.unit = 0) (r : FieldRead cx.st s x)
    (mapping : cx.locals.lookup x = some v) (ty : env v = some .int) :
    tr (k+4) .empty env cx (s.after bounds x) = .ok ⟨.int,⟨.var v,.var ty⟩⟩ := by
  exact projection (s := s) h.layout u r.base
    (asInt (localTerm (k := k) h u s.base r.res mapping ty))

theorem bracedBool {e : SExpr} {p : T env .bool} (h : Reads cx.st) (sp : Span)
    (hit : tr k .empty env cx e = .ok ⟨.bool,p⟩) :
    trAt (k+3) .empty env cx .bool (braced sp e) = .ok p := by
  apply asBool
  unfold braced
  rw [tr.eq_def]
  simp only [h.layout.wantAt cx rfl,trBlock,hit]

/-- The same scalar successor under the formal parameter of hc_nxt and
under the extra inlining frames of weakly_fair. -/
def update (ok : env "self" = some .int) : T env .int :=
  let a : T env .int := ⟨.var "self",.var ok⟩
  Tm.ite (Tm.not (Tm.eq a (Tm.intLit 12))) (Tm.add a (Tm.intLit 1)) (Tm.intLit 1)

theorem updateTerm {t : Tick} (h : Layout cx.st bounds 0) (u : cx.unit = 0)
    (self : cx.self = some "self") (ok : env "self" = some .int) (r : TickReads cx.st bounds 0 t) :
    tr (k+9) .empty env cx (t.body bounds) = .ok ⟨.int,update ok⟩ := by
  have test := now (k := k+2) (s := t.test) h u self ok r.test
  have limit := literal (env := env) (k := k+3) (n := 12) (sp := t.limit) h u r.limit
  have cond := compareInt true t.cond h (l := t.test.now bounds) (r := lit 12 t.limit)
    (noBits h u r.lhs (.inl rfl)) (noBits h u r.limit (.inr rfl)) test limit
  have value := now (k := k) (s := t.value) h u self ok r.value
  have one := literal (env := env) (k := k+2) (n := 1) (sp := t.one) h u r.one
  have yes := arithmetic false t.add h (l := t.value.now bounds) (r := lit 1 t.one)
    (noBits h u r.hr (.inl rfl)) (noBits h u r.one (.inr rfl)) (asInt value) one
  have no : trAt (k+8) .empty env cx .int (braced t.no (lit 1 t.reset)) =
      .ok (Tm.intLit 1) := by
    have hit : tr (k+5) .empty env cx (lit 1 t.reset) = .ok ⟨.int,Tm.intLit 1⟩ := by
      have bv := noBits h u r.reset (.inr rfl)
      simp only [lit,tr,h.wantAt cx rfl,bv]
      rfl
    apply asInt
    unfold braced
    rw [tr.eq_def]
    simp only [h.wantAt cx rfl,trBlock,hit]
  exact conditional t.yes h u r.ite (asBool cond) (block yes) no

end Pipeline.Surface.Tr.LiveClock
