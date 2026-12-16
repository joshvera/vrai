import Pipeline.Surface.Tr.Whole.Records.Inline
import Pipeline.Surface.Tr.Whole.Records.Example

/-! Two siblings from scripts/whole_inline.spock. The only hypotheses of
the instance are the recording check and facts about its tables. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.InlineExample
open _root_.Surface
open Witness (ident path ty)
open Example (start keep site)
open Whole2 (Ref)

def other : StructItem :=
  ⟨ident "Other" 7,[],[⟨ident "enabled" 15,ty "Bool" 24,⟨15,28⟩⟩],[],⟨0,30⟩⟩
def cell : StructItem :=
  ⟨ident "Cell" 38,[],[⟨ident "count" 45,ty "Nat" 52,⟨45,55⟩⟩,
    ⟨ident "enabled" 57,ty "Bool" 66,⟨57,70⟩⟩],[],⟨31,72⟩⟩

def name (quiet : Bool) := if quiet then "quiet" else "plain"
def offset (quiet : Bool) := if quiet then 413 else 258
def initial (o : Nat) := site start (o+25) (o+36) (o+18)
def step (o : Nat) := site keep (o+49) (o+59) (o+42)
def allowed (o : Nat) : Option Group :=
  some ⟨⟨o+65,o+76⟩,⟨o+79,o+100⟩,⟨o+65,o+101⟩,[site Example.no (o+80) (o+88),site Example.yes (o+90) (o+99)]⟩
def safe (o : Nat) : Option Group :=
  some ⟨⟨o+106,o+116⟩,⟨o+119,o+151⟩,⟨o+106,o+152⟩,
    [site Example.yes (o+120) (o+129),site Example.no (o+131) (o+139),site Example.yes (o+141) (o+150)]⟩
def flag (quiet : Bool) : Option Whole2.Flag :=
  if quiet then some ⟨⟨570,578⟩,⟨581,586⟩,⟨570,587⟩,false⟩ else none

def model (quiet : Bool) : ModelItem :=
  let o := offset quiet
  ⟨ident (name quiet) (o+6),none,[(initial o).entry "init",(step o).entry "next"] ++
    (group "constraints" (allowed o) ++ group "invariants" (safe o) ++ Whole2.flags (flag quiet)),
    ⟨o,if quiet then 589 else 412⟩⟩

def file : SourceFile := ⟨"scripts/whole_inline.spock",some "whole_inline",⟨[
  .struct other,.struct cell,.impl {
    ty := ident "Cell" 78, typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [], span := ⟨73,257⟩, items := [start,keep,Example.yes,Example.no] },
  .model (model false),.model (model true)]⟩⟩
def graph : Graph := ⟨file.path,"scripts",["plain","quiet"],[("plain",none),("quiet",none)],[file]⟩

def input (st : Check.St) (quiet : Bool) : Input :=
  let o := offset quiet
  ⟨st,0,1,cell,[⟨"count",.nat⟩,⟨"enabled",.bool⟩],PairTy,initial o,step o,allowed o,safe o,flag quiet⟩

def refs (p : Input) := p.init :: p.next :: p.predicates

structure Tables (st : Check.St) (q : Bool) : Prop where
  checked : Check.checkModel graph (name q) true = .ok st
  identity : Identity st file (model q)
  entries : st.model.entries = (model q).entries
  root : st.units[0]!.pre = ""
  plain : NamedLt.Plain st
  state : st.stateTy = some (.def_ 1)
  slot : st.types[1]? = some ⟨"Cell",.struct [⟨"count",.nat⟩,⟨"enabled",.bool⟩]⟩
  home : st.typeUnits[1]? = some 0
  sites : ∀ r ∈ refs (input st q),
    st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) = some (.fn r.key) ∧
    st.fnDefs.get? r.key = some (r.decl,r.unit)
  ty : ((input st q).init.cx st).tyAtRec 0 ⟨114,146⟩ = some (.def_ 1)
  num : ((input st q).init.cx st).tyAtRec 0 ⟨143,144⟩ = some .nat

variable {st : Check.St} {q : Bool}

private theorem installed (h : Tables st q) (r : Ref) (mem : r ∈ refs (input st q)) :
    Installed graph st r := by
  refine ⟨?_,(h.sites r mem).1,(h.sites r mem).2⟩
  simp only [refs,Input.predicates,input,allowed,safe,items,Option.map_some,Option.getD_some,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨file,ident "Cell" 78,rfl,?_,rfl,rfl⟩
  all_goals first
    | exact .head _
    | exact .tail _ (.head _)
    | exact .tail _ (.tail _ (.head _))
    | exact .tail _ (.tail _ (.tail _ (.head _)))

theorem valid (h : Tables st q) : Valid FromInline graph (name q) (input st q) := by
  have i := installed h (input st q).init (.head _)
  have n := installed h (input st q).next (.tail _ (.head _))
  refine ⟨⟨rfl,h.root,?_,file,model q,rfl,rfl,?_,rfl,rfl,h.identity,h.entries,rfl⟩,
    h.checked,⟨file,rfl⟩,h.plain,⟨i.source,rfl,i.site,i.table⟩,⟨n.source,rfl,n.site,n.table⟩,
    ⟨file,rfl,.tail _ (.head _)⟩,rfl,rfl,h.state,?_,h.home,
    fun r mem => installed h r (.tail _ (.tail _ mem))⟩
  · cases q <;> decide
  · cases q <;> rfl
  · change st.types[1]? = some ⟨st.units[0]!.pre ++ "Cell",_⟩
    rw [h.root]
    exact h.slot

theorem covered (h : Tables st q) : Covered counters (input st q) := by
  have l : Counter st 1 0 "Cell" "count" "enabled" := ⟨h.slot,h.state,h.home,h.plain.clear⟩
  refine ⟨.counter l rfl,?_,⟨h.plain,⟨181,185⟩,⟨165,169⟩,⟨179,187⟩,rfl,rfl,rfl⟩,?_⟩
  · exact ⟨_,path "Cell" 114,ident "count" 136,ident "enabled" 121,⟨143,144⟩,⟨130,134⟩,
      true,⟨114,146⟩,⟨112,148⟩,rfl,l,h.plain,by decide,rfl,rfl,rfl,h.ty,h.num⟩
  · intro r mem
    simp only [Input.predicates,input,allowed,safe,items,Option.map_some,Option.getD_some,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨h.plain,_,⟨⟨199,203⟩,⟨213,221⟩,rfl,rfl,rfl⟩,.literal true ⟨215,219⟩⟩
      | exact ⟨h.plain,_,⟨⟨232,236⟩,⟨246,255⟩,rfl,rfl,rfl⟩,.literal false ⟨248,253⟩⟩

theorem translated (h : Tables st q) :
    ∃ t, accept graph (name q) = .ok t ∧ Retains (input st q) t ∧
      Front.lay st Front.layDepth (.def_ 1) = some t.model.S ∧ t.model.M.deadlock = !q := by
  obtain ⟨t,_,_,ok,_,_,kept⟩ := inlineComplete countersSound (valid h) (covered h)
  refine ⟨t,ok,kept,Inline.layout (valid h) kept,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := kept
  change (input st q).deadlock = !q
  cases q <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.InlineExample

namespace Pipeline.Surface.Tr.Fragment.Whole.Records

/-- The census can rule out the fixture grammar by inspecting the checked
state slot alone, without making any assumption about body translation. -/
theorem Inline.counterSlot {p : Input} (h : Covered counters p) :
    ∃ owner x y, p.st.stateTy = some (.def_ p.id) ∧
      p.st.types[p.id]? = some ⟨owner,.struct [⟨x,.nat⟩,⟨y,.bool⟩]⟩ := by
  have init : Initialize p := h.initial
  obtain ⟨_,_,_,_,_,_,_,_,_,_,l,_⟩ := init
  exact ⟨_,_,_,l.state,l.slot⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records
