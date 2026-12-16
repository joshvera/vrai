import Pipeline.Surface.Tr.Handshake.Source

/-! State is a triple of unrestricted integers. The two membership tests
come from inv. There is no generated range invariant. -/

namespace Pipeline.Surface.Tr.Handshake
open _root_.Surface TypedTLA
open RangeState (lookupTy)

abbrev S : Ty := .pair .int (.pair .int .int)
abbrev Env := Pipeline.Model.selfTy S
abbrev EmptyEnv := RangeState.Closed
abbrev Term := RangeState.T
abbrev ActionAt (env : TyEnv) := Ta .empty env S

def triple {env} (p c x : Term env .int) : Term env S := Tm.pair p (Tm.pair c x)
def here : Term Env S := ⟨.var "self",.var rfl⟩
def pVal := Tm.fst here
def cVal := Tm.fst (Tm.snd here)
def xVal := Tm.snd (Tm.snd here)
def Port.value : Port → Term Env .int
  | .p => pVal
  | .c => cVal
def Port.condition : Port → Term Env .bool
  | .p => Tm.eq pVal cVal
  | .c => Tm.not (Tm.eq pVal cVal)
def Port.changed (i : Port) := Tm.mod (Tm.add i.value (Tm.intLit 1)) (Tm.intLit 2)
def Port.result : Port → Term Env S
  | .p => triple Port.p.changed cVal xVal
  | .c => triple pVal Port.c.changed xVal
def Port.action (i : Port) : ActionAt Env := Ta.req i.condition (Ta.ret i.result)
def initT : ActionAt EmptyEnv := Ta.ret (triple (Tm.intLit 0) (Tm.intLit 0) (Tm.intLit 0))
def nextT : ActionAt Env := Ta.any [Port.p.action,Port.c.action]

def bitsT : Term Env (.set .int) :=
  Tm.setInsert (Tm.intLit 0) (Tm.setInsert (Tm.intLit 1) (Tm.setEmpty .int))
def invT := Tm.and (Tm.mem pVal bitsT) (Tm.mem cVal bitsT)

def slots : List Check.Field := [⟨"p",.int⟩,⟨"c",.int⟩,⟨"x",.int⟩]
def types : List Ty := [.int,.int,.int]

structure Layout (st : Check.St) : Prop where
  record : st.types[0]? = some ⟨"State",.struct slots⟩
  unit : st.typeUnits[0]? = some 0
  state : st.stateTy = some (.def_ 0)
  clear : st.opaqueTys = []
  want : st.wantAt = ∅
  mono : st.monoTy = ∅
  meet : st.monoWant = ∅
  monoRes : st.monoRes = ∅

structure Projection (st : Check.St) (s : Site) : Prop where
  base : lookupTy st s.base = some (.def_ 0)
  ty : lookupTy st s.outer = some .int

structure StepReads (st : Check.St) (a : StepSite) : Prop where
  left : Projection st a.left
  right : Projection st a.right
  record : lookupTy st a.record = some (.def_ 0)
  value : Projection st a.value
  one : lookupTy st a.one = some .int
  add : lookupTy st a.add = some .int
  two : lookupTy st a.two = some .int

structure MemberReads (st : Check.St) (s : MemberSite) : Prop where
  value : Projection st s.value
  zero : lookupTy st s.zero = some .int
  one : lookupTy st s.one = some .int
  set : lookupTy st s.set = some (.set .int)
  outer : lookupTy st s.outer = some .bool

structure ActionDecl (st : Check.St) (key : String) (f : SFn) : Prop where
  decl : st.fnDefs.get? key = some (f,0)
  sig : st.callables.get? key = some (.action [.def_ 0] (.def_ 0))

structure Reads (st : Check.St) : Prop extends Layout st where
  settings : st.model.entries = entries
  effects : st.effects = []
  ops : st.fxOps = []
  start : st.resAt.get? (0,1081,1092) = some (.fn "State::init")
  move : st.resAt.get? (0,1105,1116) = some (.fn "State::next")
  invRes : st.resAt.get? (0,1136,1146) = some (.fn "State::inv")
  first : st.resAt.get? (0,931,944) = some (.fn "State::producer_step")
  second : st.resAt.get? (0,953,966) = some (.fn "State::consumer_step")
  init : st.fnDefs.get? "State::init" = some (initFn,0)
  next : st.fnDefs.get? "State::next" = some (nextFn,0)
  inv : st.fnDefs.get? "State::inv" = some (invFn,0)
  prod : ActionDecl st "State::producer_step" producer
  cons : ActionDecl st "State::consumer_step" consumer
  initRec : lookupTy st ⟨589,615⟩ = some (.def_ 0)
  p0 : lookupTy st ⟨600,601⟩ = some .int
  c0 : lookupTy st ⟨606,607⟩ = some .int
  x0 : lookupTy st ⟨612,613⟩ = some .int
  produce : StepReads st prodSite
  consume : StepReads st consSite
  left : MemberReads st leftSite
  right : MemberReads st rightSite

variable {st : Check.St} {cx : Cx}

theorem Layout.lay (h : Layout st) : Front.lay st Front.layDepth (.def_ 0) = some S := by
  rw [Front.layDepth,Front.lay]
  simp only [h.clear,h.record]; rfl

theorem Layout.stateOf (h : Layout st) : Tr.stateOf st = .ok (.def_ 0,S) := by
  simp only [Tr.stateOf,h.state,h.lay]; rfl

theorem Layout.noCheck (h : Layout st) : typeOkOf st (.def_ 0) S 0 = .ok none := by
  let cx : Cx := { st, unit := 0, fn := "type_ok" }
  have whole : tyOk cx 0 400 (.def_ 0) (fun _ => Tm.var (Φ := .empty) "self") = .ok none := by
    rw [tyOk]
    simp only [cx,h.clear,h.record,h.unit]; rfl
  dsimp only [typeOkOf]
  rw [whole]; rfl

theorem Layout.noWant (h : Layout cx.st) (s : Span) : cx.wantAtRec cx.unit s = none := by
  rw [Cx.wantAtRec,h.want,h.meet]; simp

theorem Layout.read {s : Span} {c : Check.Ty} (h : Layout cx.st) (u : cx.unit = 0)
    (ty : lookupTy cx.st s = some c) : cx.tyAtRec cx.unit s = some c := by
  rw [Cx.tyAtRec,h.mono,u]
  unfold lookupTy at ty
  rw [ty]; simp

theorem Layout.res {s : Span} {r : Check.Res} (h : Layout cx.st) (u : cx.unit = 0)
    (hit : cx.st.resAt.get? (0,s.lo,s.hi) = some r) : cx.resAtRec cx.unit s = some r := by
  rw [Cx.resAtRec,h.monoRes,u,hit]; simp

end Pipeline.Surface.Tr.Handshake
