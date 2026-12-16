import Pipeline.Surface.Tr.RangeState.Selection

/-! F0019 / #248. The six declarations reachable from recurring_windows,
in their original positions. Keep the other model in the input graph. -/

namespace Pipeline.Surface.Tr.TideFerry
open _root_.Surface TypedTLA
open RangeState (ident path named bin branch)

def phases : TypeItem :=
  ⟨ident "Phase" ⟨217,222⟩,[],.variant [
    ⟨ident "Closed" ⟨227,233⟩,.none,⟨227,233⟩⟩,
    ⟨ident "Open" ⟨236,240⟩,.none,⟨236,240⟩⟩,
    ⟨ident "Across" ⟨243,249⟩,.none,⟨243,249⟩⟩],⟨212,249⟩⟩

def stateDecl : StructItem :=
  ⟨ident "State" ⟨258,263⟩,[],[⟨ident "phase" ⟨266,271⟩,named "Phase" ⟨273,278⟩,
    ⟨266,278⟩⟩],[],⟨251,280⟩⟩

def tag (x : String) (s : Span) : SExpr := .mk (.path (path x s)) s
def build (s f outer : Span) (v : SExpr) : SExpr :=
  .mk (.struct (path "State" s) [] [(ident "phase" f,some v)] none) outer
def field (s f sp : Span) : SExpr := .mk (.field (.mk .selfValue s) (ident "phase" f)) sp
def ref (name : String) (s m sp : Span) : SExpr :=
  .mk (.path ⟨[ident "State" s,ident name m],sp⟩) sp
def unary (op : String) (s sp : Span) (e : SExpr) : SExpr :=
  .mk (.call (.mk (.path (path op s)) s) [.mk none e]) sp

def initBody := build ⟨324,329⟩ ⟨332,337⟩ ⟨324,347⟩ (tag "Closed" ⟨339,345⟩)
def initFn : SFn := ⟨false,.action,ident "init" ⟨306,310⟩,none,[],named "State" ⟨316,321⟩,
  .mk [] initBody ⟨322,349⟩,⟨299,349⟩,[]⟩

def canTurn := bin .ne (field ⟨400,404⟩ ⟨405,410⟩ ⟨400,410⟩) (tag "Across" ⟨414,420⟩) ⟨400,420⟩
def isClosed := bin .eq (field ⟨448,452⟩ ⟨453,458⟩ ⟨448,458⟩) (tag "Closed" ⟨462,468⟩) ⟨448,468⟩
def toggle := branch isClosed (tag "Open" ⟨471,475⟩)
  (.mk (.block (.mk [] (tag "Closed" ⟨485,491⟩) ⟨483,493⟩)) ⟨483,493⟩) ⟨469,477⟩ ⟨445,493⟩
def turnBody := build ⟨430,435⟩ ⟨438,443⟩ ⟨430,495⟩ toggle
def turnFn : SFn := ⟨false,.action,ident "turn" ⟨362,366⟩,some ⟨.move,⟨367,371⟩⟩,[],
  named "State" ⟨376,381⟩,.mk [.require canTurn ⟨392,421⟩] turnBody ⟨382,501⟩,⟨355,501⟩,[]⟩

def canSail := bin .eq (field ⟨552,556⟩ ⟨557,562⟩ ⟨552,562⟩) (tag "Open" ⟨566,570⟩) ⟨552,570⟩
def sailBody := build ⟨580,585⟩ ⟨588,593⟩ ⟨580,603⟩ (tag "Across" ⟨595,601⟩)
def sailFn : SFn := ⟨false,.action,ident "sail" ⟨514,518⟩,some ⟨.move,⟨519,523⟩⟩,[],
  named "State" ⟨528,533⟩,.mk [.require canSail ⟨544,571⟩] sailBody ⟨534,609⟩,⟨507,609⟩,[]⟩

def invoke (name : String) (s m sp : Span) : SExpr :=
  .mk (.method (.mk .selfValue s) (ident name m) []) sp
def turnCall := invoke "turn" ⟨650,654⟩ ⟨655,659⟩ ⟨650,661⟩
def sailCall := invoke "sail" ⟨663,667⟩ ⟨668,672⟩ ⟨663,674⟩
def nextBody : SExpr := .mk (.any [] (.arms [turnCall,sailCall])) ⟨644,676⟩
def nextFn : SFn := ⟨false,.action,ident "next" ⟨622,626⟩,some ⟨.move,⟨627,631⟩⟩,[],
  named "State" ⟨636,641⟩,.mk [] nextBody ⟨642,678⟩,⟨615,678⟩,[]⟩

def arrived := bin .eq (field ⟨710,714⟩ ⟨715,720⟩ ⟨710,720⟩) (tag "Across" ⟨724,730⟩) ⟨710,730⟩
def acrossFn : SFn := ⟨false,.fn,ident "across" ⟨687,693⟩,some ⟨.move,⟨694,698⟩⟩,[],
  named "Bool" ⟨703,707⟩,.mk [] arrived ⟨708,732⟩,⟨684,732⟩,[]⟩
def inProp := ref "across" ⟨785,790⟩ ⟨792,798⟩ ⟨785,798⟩
def formula := unary "eventually" ⟨774,784⟩ ⟨774,799⟩ inProp
def propFn : SFn := ⟨false,.fn,ident "eventually_across" ⟨740,757⟩,none,[],
  named "Temporal" ⟨763,771⟩,.mk [] formula ⟨772,801⟩,⟨737,801⟩,[]⟩

def initRef := ref "init" ⟨842,847⟩ ⟨849,853⟩ ⟨842,853⟩
def nextRef := ref "next" ⟨866,871⟩ ⟨873,877⟩ ⟨866,877⟩
def turnFair := unary "weakly_fair" ⟨895,906⟩ ⟨895,919⟩
  (ref "turn" ⟨907,912⟩ ⟨914,918⟩ ⟨907,918⟩)
def sailFair (op : String) := unary op ⟨921,934⟩ ⟨921,947⟩
  (ref "sail" ⟨935,940⟩ ⟨942,946⟩ ⟨935,946⟩)
def fairList (op : String) : SExpr := .mk (.seq [turnFair,sailFair op]) ⟨894,948⟩
def propRef := ref "eventually_across" ⟨968,973⟩ ⟨975,992⟩ ⟨968,992⟩
def requests : SExpr := .mk (.seq [propRef]) ⟨967,993⟩
def stopRef := ref "across" ⟨1010,1015⟩ ⟨1017,1023⟩ ⟨1010,1023⟩

def entries (op : String) : List _root_.Surface.ModelEntry := [
  .set (ident "init" ⟨835,839⟩) initRef ⟨835,854⟩,
  .set (ident "next" ⟨859,863⟩) nextRef ⟨859,878⟩,
  .set (ident "fairness" ⟨883,891⟩) (fairList op) ⟨883,949⟩,
  .set (ident "properties" ⟨954,964⟩) requests ⟨954,994⟩,
  .set (ident "terminal" ⟨999,1007⟩) stopRef ⟨999,1024⟩]

def methods : ImplItem :=
  { ty := ident "State" ⟨287,292⟩, typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [], span := ⟨282,803⟩, items := [initFn,turnFn,sailFn,nextFn,acrossFn,propFn] }

def source (other : ModelItem) (lowered : List (String × Option String)) : _root_.Surface.Graph :=
  let file : SourceFile := ⟨"examples/tide_ferry.spock",some "tide_ferry",⟨[
    .type phases,.struct stateDecl,.impl methods,
    .model ⟨ident "recurring_windows" ⟨811,828⟩,none,entries "strongly_fair",⟨805,1026⟩⟩,
    .model other]⟩⟩
  ⟨file.path,"examples",["recurring_windows","windows_missed"],lowered,[file]⟩

end Pipeline.Surface.Tr.TideFerry
