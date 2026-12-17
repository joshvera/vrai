import Pipeline.Surface.Tr.Whole2.Composition

/-! First real input. Leave every unused method and sibling model in the
graph. The census compares the complete reconstruction with the parser. -/

namespace Pipeline.Surface.Tr.Fragment.Whole2.Plant
open _root_.Surface Preservation
open Witness (ident path ty ref)

def record : StructItem :=
  ⟨ident "State" 151,[],[⟨ident "phase" 159,ty "Int" 166,⟨159,169⟩⟩],[],⟨144,171⟩⟩

def setPhase (lo hi : Nat) (e : SExpr) : SExpr :=
  .mk (.struct (path "State" lo) [] [(ident "phase" (lo+8),some e)] none) ⟨lo,hi⟩

def start : SFn :=
  ⟨false,.action,ident "init" 197,none,[],ty "State" 207,
    .mk [] (setPhase 215 233 (.mk (.int 0) ⟨230,231⟩)) ⟨213,235⟩,⟨190,235⟩,[]⟩

def move : SFn :=
  ⟨false,.action,ident "move_to" 247,Witness.receiver 255,
    [.mk (ident "dest" 261) (ty "Int" 267) ⟨261,270⟩],ty "State" 275,
    .mk [] (setPhase 283 304 (ref "dest" 298)) ⟨281,306⟩,⟨240,306⟩,[]⟩

def one := call (ident "move_to" 395) ⟨390,394⟩ ⟨403,404⟩ ⟨390,405⟩ 1
def two := call (ident "move_to" 412) ⟨407,411⟩ ⟨420,421⟩ ⟨407,422⟩ 2
def three := call (ident "move_to" 448) ⟨443,447⟩ ⟨456,457⟩ ⟨443,458⟩ 3

def branches : List _root_.Surface.Arm := [
  .mk (.mk (.int 0) ⟨379,380⟩) (.mk (.any [] (.arms [one,two])) ⟨384,424⟩) ⟨379,424⟩,
  .mk (.mk (.int 2) ⟨438,439⟩) three ⟨438,458⟩,
  .mk (.mk .wild ⟨472,473⟩) (.mk .selfValue ⟨477,481⟩) ⟨472,481⟩]

def step : SFn :=
  ⟨false,.action,ident "next" 318,Witness.receiver 323,[],ty "State" 332,
    .mk [] (.mk (.match_ (scrutinee (ident "phase" 359) ⟨354,358⟩ ⟨354,364⟩)
      branches) ⟨348,492⟩) ⟨338,498⟩,⟨311,498⟩,[]⟩

def plan : Plan :=
  ⟨⟨ident "State" 951,ident "init" 958,⟨951,962⟩,⟨951,962⟩,⟨944,948⟩,⟨944,963⟩,start,0,"State::init"⟩,
   ⟨ident "State" 975,ident "next" 982,⟨975,986⟩,⟨975,986⟩,⟨968,972⟩,⟨968,987⟩,step,0,"State::next"⟩,
   some ⟨⟨992,1000⟩,⟨1003,1008⟩,⟨992,1009⟩,false⟩, ⟨"State",[],[("phase",.int)]⟩⟩

def model : ModelItem := ⟨ident "plant" 932,none,plan.entries,⟨926,1011⟩⟩

structure Rest where
  methods : List SFn
  items : List _root_.Surface.Item
  lowered : List (String × Option String)

def file (r : Rest) : SourceFile :=
  ⟨"specs/fair_recovery.spock",some "fair_recovery",⟨.struct record :: .impl {
    ty := ident "State" 178, typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [], span := ⟨173,924⟩, items := start :: move :: step :: r.methods } ::
    .model model :: r.items⟩⟩

def graph (r : Rest) : Graph :=
  ⟨(file r).path,"specs",["plant","ordinary","fair","unfair_parking"],r.lowered,[file r]⟩

def job (r : Rest) : Job Plan := ⟨graph r,"plant",plan⟩
def helper : InlineResolution.Target := ⟨"State::move_to",move,0⟩
def caller (st : Check.St) := plan.next.caller st

structure Tables (st : Check.St) : Prop where
  plain : NamedLt.Plain st
  root : st.units[0]!.pre = ""
  entries : st.model.entries = model.entries
  init : st.fnDefs.get? "State::init" = some (start,0)
  next : st.fnDefs.get? "State::next" = some (step,0)
  setter : st.fnDefs.get? "State::move_to" = some (move,0)
  initRef : st.resAt.get? (0,951,962) = some (.fn "State::init")
  nextRef : st.resAt.get? (0,975,986) = some (.fn "State::next")
  state : st.stateTy = some (.def_ 0)
  slot : st.types[0]? = some ⟨"State",.struct [⟨"phase",.int⟩]⟩
  unit : st.typeUnits[0]? = some 0
  startTy : (plan.init.cx st).tyAtRec 0 ⟨215,233⟩ = some (.def_ 0)
  zero : (plan.init.cx st).tyAtRec 0 ⟨230,231⟩ = some .int
  ordinary : (st.fxOps.lookup helper.key).isSome = false
  sig : st.callables.get? helper.key = some (.action [.def_ 0,.int] (.def_ 0))
  writes : (helper.context (caller st)).tyAtRec 0 ⟨283,304⟩ = some (.def_ 0)
  localRead : (helper.context (caller st)).resAtRec 0 ⟨298,302⟩ = some (.local_ "dest")
  base : (caller st).tyAtRec 0 ⟨354,358⟩ = some (.def_ 0)
  proj : (caller st).tyAtRec 0 ⟨354,364⟩ = some .int
  first : InlineResolution.Found (caller st) ⟨395,402⟩ helper.key
  second : InlineResolution.Found (caller st) ⟨412,419⟩ helper.key
  last : InlineResolution.Found (caller st) ⟨448,455⟩ helper.key
  a : (caller st).tyAtRec 0 ⟨403,404⟩ = some .int
  b : (caller st).tyAtRec 0 ⟨420,421⟩ = some .int
  c : (caller st).tyAtRec 0 ⟨456,457⟩ = some .int

variable {st : Check.St} {r : Rest}

private theorem setter (r : Rest) (t : Tables st) (lo : Nat) {lit}
    (site : InlineResolution.Found (caller st) (ident "move_to" lo).span helper.key)
    (num : (caller st).tyAtRec 0 lit = some .int) :
    Setter (graph r) (caller st) 0 "State" "phase" (ident "move_to" lo) lit helper := by
  refine ⟨⟨file r,ident "State" 178,rfl,?_,rfl,rfl⟩,⟨t.setter,rfl⟩,site,t.sig,t.ordinary,
    ?_,num,⟨⟨255,259⟩,rfl⟩,?_⟩
  · exact .tail _ (.head _)
  · change ["State::next"].contains "State::move_to" = false
    decide
  · exact ⟨ident "dest" 261,ty "Int" 267,⟨261,270⟩,path "State" 283,ident "phase" 291,
      ident "dest" 298,⟨298,302⟩,⟨298,302⟩,⟨283,304⟩,⟨281,306⟩,rfl,rfl,rfl,rfl,t.writes,t.localRead⟩

theorem arms (r : Rest) (t : Tables st) :
    Arms (graph r) (caller st) 0 "State" "phase" 997 branches := by
  have a : Body (graph r) (caller st) 0 "State" "phase" 994 one :=
    .invoke (k := 981) (setter r t 395 t.first t.a)
  have b : Body (graph r) (caller st) 0 "State" "phase" 994 two :=
    .invoke (k := 981) (setter r t 412 t.second t.b)
  have c : Body (graph r) (caller st) 0 "State" "phase" 995 three :=
    .invoke (k := 982) (setter r t 448 t.last t.c)
  refine .more (k := 995) 0 _ _ (.choices (k := 994) _ ?_)
    (.more (k := 994) 2 _ _ c (.last (k := 993) _ _ (.stay (k := 992) _)))
  intro e mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact a
  · exact b

theorem covered (run : Check.checkModel (graph r) "plant" true = .ok st) (t : Tables st) :
    Covered (job r) := by
  have selection : Selected (job r) st 0 := by
    refine ⟨⟨file r,model,rfl,?_,rfl,rfl,t.entries⟩,.head _,run,t.plain,.direct t.entries,
      ⟨⟨file r,ident "State" 178,rfl,.head _,rfl,rfl⟩,rfl,t.initRef,t.init⟩,
      ⟨⟨file r,ident "State" 178,rfl,.tail _ (.tail _ (.head _)),rfl,rfl⟩,rfl,t.nextRef,t.next⟩,
      ?_,⟨rfl,rfl⟩,⟨file r,record,[],rfl,.head _,by simp,?_⟩⟩
    · exact .head _
    · change st.units[0]!.pre ++ "State" = "State"
      rw [t.root]; rfl
    · change schema record [] = some plan.layout
      rfl
  refine ⟨st,0,0,(fun _ => .int),["phase"],selection,t.state,t.unit,
    ⟨by simp,rfl,t.slot,?_,by decide,fun _ _ => trivial⟩,?_,?_⟩
  · change st.opaqueTys.contains 0 = false
    rw [t.plain.clear]; rfl
  · refine ⟨path "State" 215,[(ident "phase" 223,some (.mk (.int 0) ⟨230,231⟩))],
      ⟨215,233⟩,⟨213,235⟩,(fun _ => (0 : Int)),rfl,rfl,rfl,t.startTy,.refl _,?_⟩
    intro w mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,rfl,.number (by decide) t.zero⟩
  · refine ⟨⟨323,327⟩,_,⟨338,498⟩,rfl,rfl,rfl,
      .dispatch (field := ident "phase" 359) (base := ⟨354,358⟩) (proj := ⟨354,364⟩)
        ?_ t.base t.proj (arms r t) ⟨348,492⟩⟩
    change "$s" ≠ "self"
    decide

theorem admitted (run : Check.checkModel (graph r) "plant" true = .ok st) (t : Tables st) :
    ∃ out, Job.Exact Kept (job r) out :=
  selected _ (covered run t)

end Pipeline.Surface.Tr.Fragment.Whole2.Plant
