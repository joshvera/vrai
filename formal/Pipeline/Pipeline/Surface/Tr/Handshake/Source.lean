import Pipeline.Surface.Tr.RangeState.Selection

/-! F0019 / #248. Selected declarations of two_phase_handshake.mc.
The two steps share a shape. The source locations below are the keys
used by the recording checker, including the parenthesized additions. -/

namespace Pipeline.Surface.Tr.Handshake
open _root_.Surface TypedTLA
open RangeState (ident named path bin lit)

inductive Port where
  | p | c

def Port.field : Port → String
  | .p => "p"
  | .c => "c"

def Port.test : Port → _root_.Surface.BinaryOp
  | .p => .eq
  | .c => .ne

def stateDecl : StructItem :=
  ⟨ident "State" ⟨492,497⟩,[],[
    ⟨ident "p" ⟨504,505⟩,named "Int" ⟨507,510⟩,⟨504,510⟩⟩,
    ⟨ident "c" ⟨516,517⟩,named "Int" ⟨519,522⟩,⟨516,522⟩⟩,
    ⟨ident "x" ⟨528,529⟩,named "Int" ⟨531,534⟩,⟨528,534⟩⟩],[],⟨485,537⟩⟩

def initBody : SExpr := .mk (.struct (path "State" ⟨589,594⟩) [] [
  (ident "p" ⟨597,598⟩,some (lit 0 ⟨600,601⟩)),(ident "c" ⟨603,604⟩,some (lit 0 ⟨606,607⟩)),
  (ident "x" ⟨609,610⟩,some (lit 0 ⟨612,613⟩))] none) ⟨589,615⟩
def initFn : SFn := ⟨false,.action,ident "init" ⟨563,567⟩,none,[],named "State" ⟨573,578⟩,
  .mk [] initBody ⟨579,621⟩,⟨556,621⟩,[]⟩

abbrev Site := RangeState.Site

def readPort (i : Port) (s : Site) : SExpr :=
  .mk (.field (.mk .selfValue s.base) (ident i.field s.field)) s.outer

structure StepSite where
  left : Site
  right : Site
  test : Span
  stmt : Span
  owner : Span
  base : Span
  field : Span
  value : Site
  one : Span
  add : Span
  two : Span
  rem : Span
  record : Span

def prodSite : StepSite :=
  ⟨⟨⟨681,685⟩,⟨686,687⟩,⟨681,687⟩⟩,⟨⟨691,695⟩,⟨696,697⟩,⟨691,697⟩⟩,
   ⟨681,697⟩,⟨673,698⟩,⟨707,711⟩,⟨716,720⟩,⟨722,723⟩,⟨⟨726,730⟩,⟨731,732⟩,⟨726,732⟩⟩,
   ⟨735,736⟩,⟨725,737⟩,⟨740,741⟩,⟨725,741⟩,⟨707,743⟩⟩

def consSite : StepSite :=
  ⟨⟨⟨809,813⟩,⟨814,815⟩,⟨809,815⟩⟩,⟨⟨819,823⟩,⟨824,825⟩,⟨819,825⟩⟩,
   ⟨809,825⟩,⟨801,826⟩,⟨835,839⟩,⟨844,848⟩,⟨850,851⟩,⟨⟨854,858⟩,⟨859,860⟩,⟨854,860⟩⟩,
   ⟨863,864⟩,⟨853,865⟩,⟨868,869⟩,⟨853,869⟩,⟨835,871⟩⟩

def StepSite.guard (a : StepSite) (i : Port) :=
  bin i.test (readPort .p a.left) (readPort .c a.right) a.test

def StepSite.update (a : StepSite) (i : Port) (modulus : Int := 2) :=
  bin .rem (bin .add (readPort i a.value) (lit 1 a.one) a.add) (lit modulus a.two) a.rem

def StepSite.spread (a : StepSite) (i : Port) (e : SExpr) : SExpr :=
  .mk (.struct (path "Self" a.owner) [] [(ident i.field a.field,some e)]
    (some (.mk .selfValue a.base))) a.record

def StepSite.body (a : StepSite) (i : Port) := a.spread i (a.update i)

def producer : SFn := ⟨false,.action,ident "producer_step" ⟨634,647⟩,some ⟨.move,⟨648,652⟩⟩,[],
  named "State" ⟨657,662⟩,.mk [.require (prodSite.guard .p) prodSite.stmt]
    (prodSite.body .p) ⟨663,749⟩,⟨627,749⟩,[]⟩
def consumer : SFn := ⟨false,.action,ident "consumer_step" ⟨762,775⟩,some ⟨.move,⟨776,780⟩⟩,[],
  named "State" ⟨785,790⟩,.mk [.require (consSite.guard .c) consSite.stmt]
    (consSite.body .c) ⟨791,877⟩,⟨755,877⟩,[]⟩

def invoke (name : String) (s m sp : Span) : SExpr :=
  .mk (.method (.mk .selfValue s) (ident name m) []) sp
def prodCall := invoke "producer_step" ⟨926,930⟩ ⟨931,944⟩ ⟨926,946⟩
def consCall := invoke "consumer_step" ⟨948,952⟩ ⟨953,966⟩ ⟨948,968⟩
def nextBody : SExpr := .mk (.any [] (.arms [prodCall,consCall])) ⟨920,970⟩
def nextFn : SFn := ⟨false,.action,ident "next" ⟨890,894⟩,some ⟨.move,⟨895,899⟩⟩,[],
  named "State" ⟨904,909⟩,.mk [] nextBody ⟨910,976⟩,⟨883,976⟩,[]⟩

structure MemberSite where
  value : Site
  zero : Span
  one : Span
  set : Span
  outer : Span

def leftSite : MemberSite :=
  ⟨⟨⟨1013,1017⟩,⟨1018,1019⟩,⟨1013,1019⟩⟩,⟨1024,1025⟩,⟨1027,1028⟩,⟨1023,1029⟩,⟨1013,1029⟩⟩
def rightSite : MemberSite :=
  ⟨⟨⟨1033,1037⟩,⟨1038,1039⟩,⟨1033,1039⟩⟩,⟨1044,1045⟩,⟨1047,1048⟩,⟨1043,1049⟩,⟨1033,1049⟩⟩

def MemberSite.bits (s : MemberSite) (hi : Int := 1) : SExpr :=
  .mk (.set [lit 0 s.zero,lit hi s.one]) s.set
def MemberSite.test (s : MemberSite) (i : Port) (hi : Int := 1) :=
  bin .in_ (readPort i s.value) (s.bits hi) s.outer

def invBody := bin .and (leftSite.test .p) (rightSite.test .c) ⟨1013,1049⟩
def invFn : SFn := ⟨false,.fn,ident "inv" ⟨985,988⟩,some ⟨.move,⟨989,993⟩⟩,[],
  named "Bool" ⟨998,1002⟩,.mk [] invBody ⟨1003,1055⟩,⟨982,1055⟩,[]⟩

def ref (name : String) (s m sp : Span) : SExpr :=
  .mk (.path ⟨[ident "State" s,ident name m],sp⟩) sp
def initRef := ref "init" ⟨1081,1086⟩ ⟨1088,1092⟩ ⟨1081,1092⟩
def nextRef := ref "next" ⟨1105,1110⟩ ⟨1112,1116⟩ ⟨1105,1116⟩
def invRef := ref "inv" ⟨1136,1141⟩ ⟨1143,1146⟩ ⟨1136,1146⟩
def requests : SExpr := .mk (.seq [invRef]) ⟨1135,1147⟩

def entries : List _root_.Surface.ModelEntry := [
  .set (ident "init" ⟨1074,1078⟩) initRef ⟨1074,1093⟩,
  .set (ident "next" ⟨1098,1102⟩) nextRef ⟨1098,1117⟩,
  .set (ident "invariants" ⟨1122,1132⟩) requests ⟨1122,1148⟩]

def methods : ImplItem :=
  { ty := ident "State" ⟨544,549⟩, typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [], span := ⟨539,1057⟩, items := [initFn,producer,consumer,nextFn,invFn] }

def source (lowered : List (String × Option String)) : _root_.Surface.Graph :=
  let file : SourceFile := ⟨"specs/two_phase_handshake.spock",some "two_phase_handshake",⟨[
    .struct stateDecl,.impl methods,.model ⟨ident "mc" ⟨1065,1067⟩,none,entries,⟨1059,1150⟩⟩]⟩⟩
  ⟨file.path,"specs",["mc"],lowered,[file]⟩

end Pipeline.Surface.Tr.Handshake
