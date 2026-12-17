import Pipeline.Surface.Tr.Whole.Lock.Layout

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)

/-! Source shapes and original byte offsets from specs/lock.spock.
The executable fixture compares every method with the parser graph. -/

def binder (v : String) (x : Nat) : SBinder :=
  .mk (.mk (.path (path v x)) ⟨x,x+1⟩) (.type (ty "Proc" (x+3))) ⟨x,x+7⟩
def localVar (v : String) (x : Nat) : SExpr := .mk (.path (path v x)) ⟨x,x+1⟩
def tag (v : String) (x : Nat) : SExpr := .mk (.path (path v x)) ⟨x,x+2⟩
def num (n : Int) (x : Nat) : SExpr := .mk (.int n) ⟨x,x+1⟩
def recv (x : Nat) : SExpr := .mk .selfValue ⟨x,x+4⟩
def pc (x : Nat) : SExpr := .mk (.field (recv x) (ident "pc" (x+5))) ⟨x,x+7⟩
def flag (x : Nat) : SExpr := .mk (.field (recv x) (ident "lock" (x+5))) ⟨x,x+9⟩
def indexed (x : Nat) : SExpr := .mk (.index (pc x) (localVar "p" (x+8))) ⟨x,x+10⟩

def initialMap : SExpr :=
  .mk (.mapOf (localVar "p" 453) (tag "L0" 458) [binder "p" 465]) ⟨451,474⟩
def initWrites : Families.Records.Entries :=
  [(ident "pc" 447,some initialMap),(ident "lock" 476,some (num 1 482))]
def initBody : SExpr := .mk (.struct (path "State" 439) [] initWrites none) ⟨439,485⟩
def initial : SFn :=
  ⟨false,.action,ident "init" 413,none,[],ty "State" 423,
    .mk [] initBody ⟨429,491⟩,⟨406,491⟩,[]⟩

def update (x : Nat) (v : String) : SExpr :=
  .mk (.method (pc x) (ident "update" (x+8))
    [.mk none (localVar "p" (x+15)),.mk none (tag v (x+18))]) ⟨x,x+21⟩
def writes (x : Nat) (v : String) (n : Option Int) : Families.Records.Entries :=
  (n.map fun i => (ident "lock" (x-13),some (num i (x-7)))).toList ++
    [(ident "pc" (x-4),some (update x v))]
def changeState (s x : Nat) (v : String) (n : Option Int) : SExpr :=
  .mk (.struct (path "Self" s) [] (writes x v n) (some (recv (s+9)))) ⟨s,x+23⟩
def free : SExpr := .mk (.binary .eq (flag 668) (num 1 681)) ⟨668,682⟩
def acquire (test : SExpr) : SExpr :=
  .mk (.block (.mk [.require test ⟨660,683⟩] (changeState 700 728 "Cs" (some 0))
    ⟨642,765⟩)) ⟨642,765⟩
def arm (v : String) (x y : Nat) (e : SExpr) : _root_.Surface.Arm :=
  .mk (.mk (.path (path v x)) ⟨x,x+2⟩) e ⟨x,y⟩
def arms (test : SExpr) :=
  [arm "L0" 574 622 (changeState 580 599 "L1" none),arm "L1" 636 765 (acquire test),
   arm "Cs" 778 826 (changeState 784 803 "L2" none),arm "L2" 840 897 (changeState 846 874 "L0" (some 1))]
def dispatch (test : SExpr) : SExpr := .mk (.match_ (indexed 549) (arms test)) ⟨543,908⟩
def param (x : Nat) : _root_.Surface.Param := .mk (ident "p" x) (ty "Proc" (x+3)) ⟨x,x+7⟩
def step (test : SExpr) : SFn :=
  ⟨false,.action,ident "step" 504,Witness.receiver 509,[param 515],ty "State" 527,
    .mk [] (dispatch test) ⟨533,914⟩,⟨497,914⟩,[]⟩

def stepCall : SExpr :=
  .mk (.method (recv 971) (ident "step" 976) [.mk none (localVar "p" 981)]) ⟨971,983⟩
def choice : SExpr :=
  .mk (.any [binder "p" 961] (.block (.mk [] stepCall ⟨969,985⟩))) ⟨957,985⟩
def later : SFn :=
  ⟨false,.action,ident "next" 927,Witness.receiver 932,[],ty "State" 941,
    .mk [] choice ⟨947,991⟩,⟨920,991⟩,[]⟩

def held : SExpr := .mk (.set [tag "Cs" 1056,tag "L2" 1060]) ⟨1055,1063⟩
def inCs : SExpr := .mk (.binary .in_ (indexed 1041) held) ⟨1041,1063⟩
def helper : SFn :=
  ⟨false,.fn,ident "lock_cs" 1000,Witness.receiver 1008,[param 1014],ty "Bool" 1026,
    .mk [] inCs ⟨1031,1069⟩,⟨997,1069⟩,[]⟩
def call (v : String) (x : Nat) : SExpr :=
  .mk (.method (recv x) (ident "lock_cs" (x+5)) [.mk none (localVar v (x+13))]) ⟨x,x+15⟩
def distinct : SExpr := .mk (.binary .ne (localVar "i" 1199) (localVar "j" 1204)) ⟨1199,1205⟩
def both : SExpr := .mk (.binary .and (call "i" 1212) (call "j" 1231)) ⟨1211,1247⟩
def mutex : SExpr := .mk (.binary .implies distinct (.mk (.unary .not both) ⟨1210,1247⟩)) ⟨1199,1247⟩
def exclusive : SExpr := .mk (.quant .all [binder "i" 1180,binder "j" 1189]
  (.mk [] mutex ⟨1197,1249⟩)) ⟨1176,1249⟩
def occupied : SExpr := .mk (.quant .exists_ [binder "p" 1273]
  (.mk [] (call "p" 1283) ⟨1281,1300⟩)) ⟨1266,1300⟩
def taken : SExpr := .mk (.binary .eq (flag 1305) (num 0 1318)) ⟨1305,1319⟩
def linked : SExpr := .mk (.binary .implies occupied taken) ⟨1265,1320⟩
def assertion : SExpr := .mk (.binary .and exclusive linked) ⟨1176,1320⟩
def invMethod : SFn :=
  ⟨false,.fn,ident "lock_inv" 1143,Witness.receiver 1152,[],ty "Bool" 1161,
    .mk [] assertion ⟨1166,1326⟩,⟨1140,1326⟩,[]⟩

def entry (f : SFn) (lo hi k : Nat) : Whole2.Ref :=
  ⟨ident "State" lo,ident f.name.text (lo+7),⟨lo,hi⟩,⟨lo,hi⟩,⟨k,k+4⟩,⟨k,hi+1⟩,f,0,
    "State::" ++ f.name.text⟩
def initRef := entry initial 1392 1403 1385
def nextRef := entry later 1416 1427 1409
def invRef := entry invMethod 1485 1500 0
def input (st : Check.St) (decl : StructItem) : Input :=
  ⟨st,0,1,decl,fields,State,initRef,nextRef,none,
    some ⟨⟨1471,1481⟩,⟨1484,1501⟩,⟨1471,1502⟩,[invRef]⟩,none⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
