import Pipeline.Surface.Tr.ThreeData.Source

namespace Pipeline.Surface.Tr.ThreeData
open _root_.Surface TypedTLA
open Fragment.Witness (ident path ref ty receiver)

open Fragment.Preservation.Extension

/-! Expected actions, independently of the translator. A one-field outer
State projects identically to Chan, but the call and choice scopes differ. -/

def Protocol.state : Protocol → Ty
  | .alternating => .pair .int (.pair .int (.pair .int (.pair .atom .atom)))
  | _ => .pair .atom (.pair .int .int)

def two : TypedTLA.Expr := .setInsert (.atomLit 0) (.setInsert (.atomLit 1) .setEmpty)
def three : TypedTLA.Expr :=
  .setInsert (.atomLit 0) (.setInsert (.atomLit 1) (.setInsert (.atomLit 2) .setEmpty))
def Protocol.lower : Protocol → Nat
  | .alternating => 337
  | .wire => 402
  | .channel => 339

def Protocol.bounds (p : Protocol) : RangeState.Bounds :=
  let i := p.lower
  let (owner,field) := match p with
    | .alternating => ("State","s_bit")
    | .wire => ("State","rdy")
    | .channel => ("Chan","rdy")
  ⟨owner,field,0,1,⟨i,i+1⟩,⟨i+4,i+5⟩⟩

def Protocol.bitDomain (p : Protocol) : TypedTLA.Expr :=
  (p.bounds.domain (env := Pipeline.Model.selfTy p.state)).e

def flipBit (v : TypedTLA.Expr) : TypedTLA.Expr := .sub (.intLit 1) v

namespace AB
def sb : TypedTLA.Expr := .fst (.var "self")
def sa : TypedTLA.Expr := .fst (.snd (.var "self"))
def rb : TypedTLA.Expr := .fst (.snd (.snd (.var "self")))
def sent : TypedTLA.Expr := .fst (.snd (.snd (.snd (.var "self"))))
def rcvd : TypedTLA.Expr := .snd (.snd (.snd (.snd (.var "self"))))
def write (s a r x y : TypedTLA.Expr) : Action := .ret (.pair s (.pair a (.pair r (.pair x y))))
def issue : Action := .oneOf "next.d" two <|
  .letAct "State::c_snd_new_value.d" (.var "next.d") <|
    .req (.eq sa sb) (write (flipBit sb) sa rb (.var "State::c_snd_new_value.d") rcvd)
def message : Action := .req (.not (.eq rb sb)) (write sb sa sb sent sent)
def acknowledge : Action := .req (.not (.eq rb sa)) (write sb rb rb sent rcvd)
end AB

def ready : TypedTLA.Expr := .fst (.snd (.var "self"))
def ack : TypedTLA.Expr := .snd (.snd (.var "self"))
def write (v r a : TypedTLA.Expr) : Action := .ret (.pair v (.pair r a))
def send (x : String) : Action := write (.var x) (flipBit ready) ack
def receive : Action :=
  .req (.not (.eq ready ack)) (write (.fst (.var "self")) ready (flipBit ack))

def Protocol.initial (p : Protocol) : Action := match p with
  | .alternating =>
    let s := TypedTLA.Expr.var "init.s_bit"
    .oneOf "init.s_bit" p.bitDomain <| .oneOf "init.sent" two <| .oneOf "init.rcvd" two <|
      AB.write s s s (.var "init.sent") (.var "init.rcvd")
  | _ => .oneOf "init.val" three <| .oneOf "init.rdy" p.bitDomain <|
      write (.var "init.val") (.var "init.rdy") (.var "init.rdy")

def Protocol.next : Protocol → Action
  | .alternating => .any [AB.issue,AB.message,AB.acknowledge]
  | .wire => .any [.req (.eq ready ack) (.oneOf "State::send.val" three
      (send "State::send.val")),receive]
  | .channel => .any [.oneOf "next.d" three (.letAct "State::send.d" (.var "next.d")
      (.req (.eq ready ack) (send "State::send.d"))),receive]

def Protocol.invariant (p : Protocol) : TypedTLA.Expr := match p with
  | .alternating => .and (.mem AB.sb p.bitDomain) (.and (.mem AB.sa p.bitDomain) (.mem AB.rb p.bitDomain))
  | _ => .and (.mem ready p.bitDomain) (.mem ack p.bitDomain)

def Protocol.target (p : Protocol) : Pipeline.Model :=
  { init := p.initial, next := p.next, invs := [p.invariant], cfg := elabCfg, deadlock := true
    fairness := match p with
      | .alternating => [⟨false,AB.message⟩,⟨false,AB.acknowledge⟩]
      | _ => [] }

def Protocol.result (p : Protocol) (ok : p.target.Typed p.state) (inv : Pred p.state) : TFull :=
  { model := ⟨p.target,p.state,ok⟩, assumptionsOnly := false, state := "State",
    invNames := [typesName], stabs := [], props := [], propErrs := [], ignored := [], leads := [],
    constraintNames := [], stepConstraintNames := [], stepPropNames := [], terminalName := none,
    inductiveInv := some [inv], rankings := .ok [] }

def Kept (p : Protocol) (t : TFull) : Prop :=
  ∃ ok, ∃ (inv : Pred p.state), inv.e = p.invariant ∧ t = p.result ok inv

end Pipeline.Surface.Tr.ThreeData
