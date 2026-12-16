import Pipeline.Surface.Tr.Whole.Records.Threads

/-! Both methods in increment_abstract. Keep the binder, the guard,
the two writes and the spread in the original parser tree. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Whole2 (Ref)

def thread (x t : Nat) : SBinder :=
  .mk (.mk (.path (path "t" x)) ⟨x,x+1⟩) (.type (ty "Thread" t)) ⟨x,t+6⟩

def localT (x : Nat) : SExpr := .mk (.path (path "t" x)) ⟨x,x+1⟩
def start (x : Nat) : SExpr := .mk (.path (path "Start" x)) ⟨x,x+5⟩
def done : SExpr := .mk (.path (path "Done" 600)) ⟨600,604⟩
def initialMap : SExpr := .mk (.mapOf (localT 405) (start 410) [thread 420 423]) ⟨403,431⟩
def initWrites : Families.Records.Entries :=
  [(ident "pc" 399,some initialMap),(ident "counter" 433,some (.mk (.int 0) ⟨442,443⟩))]
def first : SFn :=
  ⟨false,.action,ident "init" 365,none,[],ty "State" 375,
    .mk [] (.mk (.struct (path "State" 391) [] initWrites none) ⟨391,445⟩) ⟨381,451⟩,⟨358,451⟩,[]⟩

def readPc (x : Nat) : SExpr :=
  .mk (.field (.mk .selfValue ⟨x,x+4⟩) (ident "pc" (x+5))) ⟨x,x+7⟩
def guardExpr : SExpr :=
  .mk (.binary .eq (.mk (.index (readPc 530) (localT 538)) ⟨530,540⟩) (start 544)) ⟨530,549⟩
def update : SExpr :=
  .mk (.method (readPc 582) (ident "update" 590) [.mk none (localT 597),.mk none done]) ⟨582,605⟩
def plusOne : SExpr :=
  .mk (.binary .add (.mk (.field (.mk .selfValue ⟨616,620⟩) (ident "counter" 621)) ⟨616,628⟩)
    (.mk (.int 1) ⟨631,632⟩)) ⟨616,632⟩
def writes : Families.Records.Entries :=
  [(ident "pc" 578,some update),(ident "counter" 607,some plusOne)]
def selfExpr : SExpr := .mk .selfValue ⟨572,576⟩
def changed : SExpr := .mk (.struct (path "Self" 563) [] writes (some selfExpr)) ⟨563,634⟩
def choice : SExpr := .mk (.any [thread 498 501]
  (.block (.mk [.require guardExpr ⟨522,550⟩] changed ⟨508,644⟩))) ⟨494,644⟩
def later : SFn :=
  ⟨false,.action,ident "next" 464,Witness.receiver 469,[],ty "State" 478,
    .mk [] choice ⟨484,650⟩,⟨457,650⟩,[]⟩

def initRef : Ref := ⟨ident "State" 677,ident "init" 684,⟨677,688⟩,⟨677,688⟩,
  ⟨670,674⟩,⟨670,689⟩,first,0,"State::init"⟩
def nextRef : Ref := ⟨ident "State" 701,ident "next" 708,⟨701,712⟩,⟨701,712⟩,
  ⟨694,698⟩,⟨694,713⟩,later,0,"State::next"⟩

def initCx (st : Check.St) := initRef.cx st
def stepCx (st : Check.St) := nextRef.caller st
def inside (st : Check.St) := (stepCx st).bind "t"

structure Sites (st : Check.St) : Prop extends Tables st where
  recordInit : (initCx st).tyAtRec 0 ⟨391,445⟩ = some (.def_ 1)
  mapSite : (initCx st).tyAtRec 0 ⟨403,431⟩ = some MapField
  num : (initCx st).tyAtRec 0 ⟨442,443⟩ = some .int
  initPat : (initCx st).patTyRec 0 ⟨420,421⟩ = some Thread
  initTag : ((initCx st).bind "t").resAtRec 0 ⟨410,415⟩ = some (.ctor (.def_ 0) 0)
  stepPat : (stepCx st).patTyRec 0 ⟨498,499⟩ = some Thread
  base : (inside st).tyAtRec 0 ⟨530,534⟩ = some (.def_ 1)
  idx : (inside st).tyAtRec 0 ⟨530,540⟩ = some (.def_ 0)
  key : (inside st).resAtRec 0 ⟨538,539⟩ = some (.local_ "t")
  phase : (inside st).tyAtRec 0 ⟨544,549⟩ = some (.def_ 0)
  tag : (inside st).resAtRec 0 ⟨544,549⟩ = some (.ctor (.def_ 0) 0)
  recordStep : (inside st).tyAtRec 0 ⟨563,634⟩ = some (.def_ 1)
  base' : (inside st).tyAtRec 0 ⟨582,586⟩ = some (.def_ 1)
  recv : (inside st).tyAtRec 0 ⟨582,589⟩ = some MapField
  builtin : (inside st).resAtRec 0 ⟨590,596⟩ = none
  key' : (inside st).resAtRec 0 ⟨597,598⟩ = some (.local_ "t")
  finish : (inside st).resAtRec 0 ⟨600,604⟩ = some (.ctor (.def_ 0) 1)
  base'' : (inside st).tyAtRec 0 ⟨616,620⟩ = some (.def_ 1)
  counter : (inside st).tyAtRec 0 ⟨616,628⟩ = some .int
  one : (inside st).tyAtRec 0 ⟨631,632⟩ = some .int

abbrev Closed : TyEnv := fun _ => none
abbrev Body := Env.extend "next.t" .int
def initialPc {Δ} : Tm .empty Δ Pc := Tm.inl .bool (Tm.boolLit false)
def finalPc {Δ} : Tm .empty Δ Pc := Tm.inr .bool (Tm.boolLit false)
def chart : Tm .empty Closed MapTy := Tm.mapOf "init.t" domain initialPc
def selfVar : Tm .empty Body State := ⟨.var "self",.var rfl⟩
def keyVar : Tm .empty Body .int := ⟨.var "next.t",.var rfl⟩
def allowed : Tm .empty Body .bool := Tm.eq (Tm.mapIdx (Tm.fst selfVar) keyVar) initialPc
def updated : Tm .empty Body MapTy := Tm.mapUpdate (Tm.fst selfVar) keyVar finalPc
def added : Tm .empty Body .int := Tm.add (Tm.snd selfVar) (Tm.intLit 1)
def initAct : Ta .empty Closed State := Ta.ret (Tm.pair chart (Tm.intLit 0))
def nextAct : Ta .empty Env State :=
  Ta.oneOf "next.t" domain (Ta.req allowed (Ta.ret (Tm.pair updated added)))

variable {st : Check.St} {cx : Cx}

theorem Tables.binder (h : Tables cx.st) {Δ : TyEnv} {k x t}
    (pat : cx.patTyRec 0 ⟨x,x+1⟩ = some Thread) (unit : cx.unit = 0) :
    binderDom (k+6) .empty Δ cx ⟨x,x+1⟩ (.type (ty "Thread" t)) =
      .ok (⟨.set .int,domain⟩,Thread,true) := by
  rw [binderDom,unit,pat]
  simp only [typeDom,tyDom,Tables.bound (cx := cx) (k := k) (Δ := Δ) h h.lo h.lower,
    Tables.bound (cx := cx) (k := k) (Δ := Δ) h h.hi h.upper]
  rfl

theorem Tables.record (h : Tables cx.st) {sp}
    (site : cx.tyAtRec 0 sp = some (.def_ 1)) (unit : cx.unit = 0) :
    Families.Records.Layout cx sp 1 "State" fields [MapTy,.int] := by
  refine ⟨h.plain.want _,by rw [Cx.checkTy,unit,site]; rfl,?_,h.slot,h.row⟩
  rw [Cx.lay,h.lay]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
