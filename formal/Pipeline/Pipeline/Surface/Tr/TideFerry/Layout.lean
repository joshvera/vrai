import Pipeline.Surface.Tr.TideFerry.Source

/-! Checker facts for the three tags and the singleton state record. A
nullary payload is represented by false. No range check is generated. -/

namespace Pipeline.Surface.Tr.TideFerry
open _root_.Surface TypedTLA
open RangeState (lookupTy)

abbrev S : Ty := .sum .bool (.sum .bool .bool)
abbrev Env := Pipeline.Model.selfTy S
abbrev EmptyEnv : TyEnv := fun _ => none
abbrev Term (env : TyEnv) (t : Ty) := Tm .empty env t
abbrev ActionAt (env : TyEnv) := Ta .empty env S

def closedT {env} : Term env S := Tm.inl _ (Tm.boolLit false)
def openT {env} : Term env S := Tm.inr _ (Tm.inl _ (Tm.boolLit false))
def acrossT {env} : Term env S := Tm.inr _ (Tm.inr _ (Tm.boolLit false))
def here : Term Env S := ⟨.var "self",.var rfl⟩
def doneT := Tm.eq here acrossT
def turnT : ActionAt Env :=
  Ta.req (Tm.not doneT) (Ta.ret (Tm.ite (Tm.eq here closedT) openT closedT))
def sailT : ActionAt Env := Ta.req (Tm.eq here openT) (Ta.ret acrossT)
def initT : ActionAt EmptyEnv := Ta.ret closedT
def nextT : ActionAt Env := Ta.any [turnT,sailT]

def ctors : List Check.Ctor := [⟨"Closed",[]⟩,⟨"Open",[]⟩,⟨"Across",[]⟩]
def slots : List Check.Field := [⟨"phase",.def_ 0⟩]

structure Layout (st : Check.St) : Prop where
  tags : st.types[0]? = some ⟨"Phase",.variant ctors⟩
  record : st.types[1]? = some ⟨"State",.struct slots⟩
  unit : st.typeUnits[1]? = some 0
  state : st.stateTy = some (.def_ 1)
  clear : st.opaqueTys = []
  want : st.wantAt = ∅
  mono : st.monoTy = ∅
  meet : st.monoWant = ∅
  monoRes : st.monoRes = ∅

structure Test (st : Check.St) (a b c : Span) (i : Nat) : Prop where
  base : lookupTy st a = some (.def_ 1)
  proj : lookupTy st b = some (.def_ 0)
  ty : lookupTy st c = some (.def_ 0)
  ctor : st.resAt.get? (0,c.lo,c.hi) = some (.ctor (.def_ 0) i)

structure ActionDecl (st : Check.St) (key : String) (f : SFn) : Prop where
  decl : st.fnDefs.get? key = some (f,0)
  sig : st.callables.get? key = some (.action [.def_ 1] (.def_ 1))

structure Reads (st : Check.St) : Prop extends Layout st where
  settings : st.model.entries = entries "strongly_fair"
  effects : st.effects = []
  ops : st.fxOps = []
  start : st.resAt.get? (0,842,853) = some (.fn "State::init")
  move : st.resAt.get? (0,866,877) = some (.fn "State::next")
  init : st.fnDefs.get? "State::init" = some (initFn,0)
  next : st.fnDefs.get? "State::next" = some (nextFn,0)
  turn : ActionDecl st "State::turn" turnFn
  sail : ActionDecl st "State::sail" sailFn
  first : st.resAt.get? (0,655,659) = some (.fn "State::turn")
  second : st.resAt.get? (0,668,672) = some (.fn "State::sail")
  weak : st.resAt.get? (0,907,918) = some (.fn "State::turn")
  strong : st.resAt.get? (0,935,946) = some (.fn "State::sail")
  terminal : st.resAt.get? (0,1010,1023) = some (.fn "State::across")
  propName : st.resAt.get? (0,968,992) = none
  innerName : st.resAt.get? (0,785,798) = none
  pred : st.fnDefs.get? "State::across" = some (acrossFn,0)
  prop : st.fnDefs.get? "State::eventually_across" = some (propFn,0)
  initRec : lookupTy st ⟨324,347⟩ = some (.def_ 1)
  turnRec : lookupTy st ⟨430,495⟩ = some (.def_ 1)
  sailRec : lookupTy st ⟨580,603⟩ = some (.def_ 1)
  initTag : st.resAt.get? (0,339,345) = some (.ctor (.def_ 0) 0)
  sailTag : st.resAt.get? (0,595,601) = some (.ctor (.def_ 0) 2)
  turnGuard : Test st ⟨400,404⟩ ⟨400,410⟩ ⟨414,420⟩ 2
  sailGuard : Test st ⟨552,556⟩ ⟨552,562⟩ ⟨566,570⟩ 1
  test : Test st ⟨448,452⟩ ⟨448,458⟩ ⟨462,468⟩ 0
  stop : Test st ⟨710,714⟩ ⟨710,720⟩ ⟨724,730⟩ 2
  ite : lookupTy st ⟨445,493⟩ = some (.def_ 0)
  yes : st.resAt.get? (0,471,475) = some (.ctor (.def_ 0) 1)
  no : st.resAt.get? (0,485,491) = some (.ctor (.def_ 0) 0)

variable {st : Check.St} {cx : Cx}

theorem Layout.phase (h : Layout st) (k : Nat) :
    Front.lay st (k+5) (.def_ 0) = some S := by
  rw [Front.lay]
  simp only [h.clear,h.tags]; rfl

theorem Layout.stateType (h : Layout st) : Front.lay st Front.layDepth (.def_ 1) = some S := by
  rw [Front.layDepth,Front.lay]
  simp only [h.clear,h.record]
  change (do return Front.tupTy (← Front.layAll st 999 [.def_ 0])) = _
  rw [Front.layAll,h.phase 993]; rfl

theorem Layout.stateOf (h : Layout st) : Tr.stateOf st = .ok (.def_ 1,S) := by
  simp only [Tr.stateOf,h.state,h.stateType]; rfl

theorem Layout.phaseLay (h : Layout cx.st) : cx.lay (.def_ 0) = .ok S := by
  rw [Cx.lay,Front.layDepth,h.phase 995]; rfl

theorem Layout.payloads (h : Layout cx.st) :
    cx.payloadTys (.def_ 0) = .ok [.bool,.bool,.bool] := by
  simp only [Cx.payloadTys,Cx.ctors,h.tags]; rfl

theorem Layout.noCheck (h : Layout st) : typeOkOf st (.def_ 1) S 0 = .ok none := by
  let cx : Cx := { st, unit := 0, fn := "type_ok" }
  have plain (v : SOpen .empty) : tyOk cx 0 399 (.def_ 0) v = .ok none := by
    rw [tyOk]
    simp only [cx,h.clear,h.tags]
    erw [Layout.payloads (cx := cx) h]; rfl
  have whole : tyOk cx 0 400 (.def_ 1) (fun _ => Tm.var (Φ := .empty) "self") = .ok none := by
    have recTy : cx.st.types[1]? = some ⟨"State",.struct slots⟩ := h.record
    rw [tyOk]
    simp only [recTy,show cx.st.opaqueTys = [] from h.clear,show cx.st.typeUnits[1]? = some 0 from h.unit,
      slots,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil,List.zipIdx_cons,List.zipIdx_nil,
      Layout.phaseLay (cx := cx) h,plain]
    rfl
  dsimp only [typeOkOf]
  rw [whole]; rfl

end Pipeline.Surface.Tr.TideFerry
