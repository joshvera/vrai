import Pipeline.Surface.Tr.Whole.Records.ConstantControls
import Pipeline.Surface.Tr.Whole.Records.Example

/-! Both siblings of scripts/whole_constants.spock. The identical bodies read
LIMIT once and HUES twice (including a callee), then shadow LIMIT locally. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Constants.Siblings
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Whole2 (Ref)
open Records.Example (site)

def name (q : Bool) := if q then "large" else "small"
def shift (q : Bool) := if q then 229 else 0
def number (q : Bool) : Int := if q then 2 else 1

def setType (i : Nat) : _root_.Surface.TypeExpr :=
  .mk (.path (path "Set" i) [ty "Color" (i+4)]) ⟨i,i+10⟩
def limitDecl : ConstItem := ⟨ident "LIMIT" 29,ty "Int" 36,none,⟨23,40⟩⟩
def huesDecl : ConstItem := ⟨ident "HUES" 47,setType 53,none,⟨41,64⟩⟩

def peer (o : Nat) : Atoms.Binding :=
  ⟨0,ident "Peer" (362+o),[ident "shared" (370+o),ident "other" (378+o)],⟨357+o,385+o⟩,1⟩
def color (o : Nat) : Atoms.Binding :=
  ⟨3,ident "Color" (440+o),[ident "red" (449+o),ident "shared" (454+o)],⟨435+o,462+o⟩,0⟩
def limit (q : Bool) : Binding :=
  let o := shift q
  ⟨1,ident "LIMIT" (396+o),.mk (.int (number q)) ⟨404+o,405+o⟩,⟨390+o,406+o⟩,limitDecl,.int⟩
def hues (o : Nat) : Binding :=
  ⟨4,ident "HUES" (473+o),.mk (.set [
    pathAt (ident "shared" (481+o)) ⟨481+o,487+o⟩,pathAt (ident "red" (489+o)) ⟨489+o,492+o⟩])
    ⟨480+o,493+o⟩,⟨467+o,494+o⟩,huesDecl,.set (.def_ 0)⟩
def atoms (q : Bool) := [peer (shift q),color (shift q)]
def constants (q : Bool) := [limit q,hues (shift q)]

def colors : SFn := ⟨false,.fn,ident "colors" 68,none,[],setType 80,
  .mk [] (pathAt (ident "HUES" 93) ⟨93,97⟩) ⟨91,99⟩,⟨65,99⟩,[]⟩
def cell : StructItem :=
  ⟨ident "Cell" 107,[],[⟨ident "value" 114,ty "Int" 121,⟨114,124⟩⟩],[],⟨100,126⟩⟩
def start : SFn := ⟨false,.action,ident "start" 150,none,[],ty "Cell" 161,
  .mk [] (.mk (.struct (path "Cell" 168) []
    [(ident "value" 175,some (pathAt (ident "LIMIT" 182) ⟨182,187⟩))] none)
    ⟨168,189⟩) ⟨166,191⟩,⟨143,191⟩,[]⟩
def keep : SFn := ⟨false,.action,ident "keep" 203,Witness.receiver 208,[],ty "Cell" 217,
  .mk [] (.mk .selfValue ⟨224,228⟩) ⟨222,230⟩,⟨196,230⟩,[]⟩
def allowed : SFn := ⟨false,.fn,ident "allowed" 238,Witness.receiver 246,[],ty "Bool" 255,
  .mk [] (.mk (.binary .eq (pathAt (ident "HUES" 262) ⟨262,266⟩)
    (.mk (.call (.mk (.path (path "colors" 270)) ⟨270,276⟩) []) ⟨270,278⟩))
    ⟨262,278⟩) ⟨260,280⟩,⟨235,280⟩,[]⟩
def shadow : SFn := ⟨false,.fn,ident "shadow" 288,Witness.receiver 295,[],ty "Bool" 304,
  .mk [.let_ (.mk (.path (path "LIMIT" 315)) ⟨315,320⟩) none (.mk (.bool true) ⟨323,327⟩)
    ⟨311,328⟩] (pathAt (ident "LIMIT" 329) ⟨329,334⟩) ⟨309,336⟩,⟨285,336⟩,[]⟩

def first (o : Nat) := site start (418+o) (429+o) (411+o)
def later (o : Nat) := site keep (506+o) (516+o) (499+o)
def safe (o : Nat) : Option Group :=
  some ⟨⟨522+o,532+o⟩,⟨535+o,564+o⟩,⟨522+o,565+o⟩,
    [site allowed (536+o) (549+o),site shadow (551+o) (563+o)]⟩
def input (st : Check.St) (q : Bool) : Input :=
  let o := shift q
  ⟨st,0,2,cell,[⟨"value",.int⟩],.int,first o,later o,none,safe o,none⟩
def model (q : Bool) : ModelItem :=
  let o := shift q
  ⟨ident (name q) (345+o),none,
    [(peer o).entry.2,(limit q).entry.2,(first o).entry "init",(color o).entry.2,
     (hues o).entry.2,(later o).entry "next"] ++ group "invariants" (safe o),⟨339+o,567+o⟩⟩
def file : SourceFile := ⟨"scripts/whole_constants.spock",some "whole_constants",⟨[
  .type ⟨ident "Color" 5,[],.atoms,⟨0,11⟩⟩,.type ⟨ident "Peer" 17,[],.atoms,⟨12,22⟩⟩,
  .const limitDecl,.const huesDecl,.fn colors,.struct cell,.impl {
    ty := ident "Cell" 132, typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [], span := ⟨127,338⟩, items := [start,keep,allowed,shadow] },
  .model (model false),.model (model true)]⟩⟩
def graph : Graph := ⟨file.path,"scripts",["small","large"],[("small",none),("large",none)],[file]⟩

def initCx (st : Check.St) := (first 0).cx st
def testCx (st : Check.St) := (site allowed 0 0).caller st
def nested (st : Check.St) := callee (testCx st) "colors" 0
def shadowCx (st : Check.St) := (site shadow 0 0).caller st
def setter (st : Check.St) (q : Bool) : Site :=
  ⟨initCx st,⟨182,187⟩,limit q,992,.number (number q)⟩
def direct (st : Check.St) (q : Bool) : Site :=
  ⟨testCx st,⟨262,266⟩,hues (shift q),994,.labels 0 [1,0]⟩
def through (st : Check.St) (q : Bool) : Site :=
  ⟨nested st,⟨93,97⟩,hues (shift q),988,.labels 0 [1,0]⟩
def uses (st : Check.St) (q : Bool) := [setter st q,direct st q,through st q]

def refs (p : Input) := p.init :: p.next :: p.predicates
def closed (st : Check.St) (key : String) : Cx := {st,unit := 0,fn := "",consts := [key]}

/-- The checker sites needed by the closed binding pass and both actual expansions. -/
structure Marks (cx : Cx) (q : Bool) : Prop where
  set : cx.tyAtRec cx.unit (hues (shift q)).value.sp = some (.set (.def_ 0))
  layout : Front.lay cx.st Front.layDepth (.set (.def_ 0)) = some (.set .atom)
  shared : Label (atoms q) cx 0 1 (ident "shared" (481+shift q)) ⟨481+shift q,487+shift q⟩
  red : Label (atoms q) cx 0 0 (ident "red" (489+shift q)) ⟨489+shift q,492+shift q⟩

structure Checked (st : Check.St) (q : Bool) : Prop where
  checked : Check.checkModel graph (name q) true = .ok st
  identity : Identity st file (model q)
  entries : st.model.entries = (model q).entries
  root : st.units[0]!.pre = ""
  tables : Atoms.Tables st (atoms q)
  slots : ∀ b ∈ constants q, Slot st b
  bounds : st.boundExprs = {}
  plain : NamedLt.Plain st
  state : st.stateTy = some (.def_ 2)
  slot : st.types[2]? = some ⟨"Cell",.struct [⟨"value",.int⟩]⟩
  home : st.typeUnits[2]? = some 0
  sites : ∀ r ∈ refs (input st q),
    st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) = some (.fn r.key) ∧
    st.fnDefs.get? r.key = some (r.decl,r.unit)
  record : (initCx st).tyAtRec 0 ⟨168,189⟩ = some (.def_ 2)
  init : Resolved (setter st q)
  literal : (own (initCx st) (limit q)).tyAtRec 0 (limit q).value.sp = some .int
  rootLiteral : (closed st "LIMIT").tyAtRec 0 (limit q).value.sp = some .int
  rootSet : Marks (closed st "HUES") q
  lhs : Resolved (direct st q)
  lhsSet : Marks (own (testCx st) (hues (shift q))) q
  rhs : Resolved (through st q)
  rhsSet : Marks (own (nested st) (hues (shift q))) q
  call : (testCx st).resAtRec 0 ⟨270,276⟩ = some (.fn "colors")
  fn : st.fnDefs.get? "colors" = some (colors,0)
  sig : st.callables.get? "colors" = some (.fn [] (.set (.def_ 0)))
  result : (testCx st).tyAtRec 0 ⟨270,278⟩ = some (.set (.def_ 0))
  bit : (shadowCx st).tyAtRec 0 ⟨323,327⟩ = some .bool
  localName : ((shadowCx st).bind "LIMIT").resAtRec 0 ⟨329,334⟩ = some (.local_ "LIMIT")
  localType : ((shadowCx st).bind "LIMIT").tyAtRec 0 ⟨329,334⟩ = some .bool

variable {st : Check.St} {q : Bool}

theorem Checked.frame (h : Checked st q) :
    FromConstants (atoms q) (constants q) graph (name q) (input st q) := by
  refine ⟨rfl,h.root,?_,⟨file,model q,rfl,rfl,?_,rfl,rfl,h.identity,h.entries,?_,?_⟩,
    ?_,?_,?_,h.tables,by simp [constants],?_,?_,h.slots,?_,?_⟩
  · cases q <;> decide
  · cases q <;> rfl
  · exact List.Perm.swap "Peer" "Color" []
  · exact List.Perm.refl _
  · cases q <;> decide
  · cases q <;> decide
  · change Atoms.bindings st.model.entries = _
    rw [h.entries]; rfl
  · cases q <;> decide
  · change bindings st.model.entries = _
    rw [h.entries]; rfl
  · change requests st.model.entries = _
    rw [h.entries]; rfl
  · apply literalBounds
    intro key e u excl hit
    change st.boundExprs.get? _ = _ at hit
    simp [h.bounds] at hit

theorem Checked.valid (h : Checked st q) :
    Valid (FromConstants (atoms q) (constants q)) graph (name q) (input st q) := by
  have installed (r : Ref) (mem : r ∈ refs (input st q)) : Installed graph st r := by
    refine ⟨?_,(h.sites r mem).1,(h.sites r mem).2⟩
    simp only [refs,Input.predicates,input,safe,items,Option.map_some,Option.getD_some,
      Option.map_none,Option.getD_none,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    all_goals
      refine ⟨file,ident "Cell" 132,rfl,?_,rfl,rfl⟩
      repeat first | exact .head _ | apply List.Mem.tail
  have i := installed (input st q).init (.head _)
  have n := installed (input st q).next (.tail _ (.head _))
  refine ⟨h.frame,h.checked,⟨file,rfl⟩,h.plain,⟨i.source,rfl,i.site,i.table⟩,
    ⟨n.source,rfl,n.site,n.table⟩,⟨file,rfl,?_⟩,rfl,rfl,h.state,?_,h.home,
    fun r mem => installed r (.tail _ (.tail _ mem))⟩
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · change st.types[2]? = some ⟨st.units[0]!.pre ++ "Cell",_⟩
    rw [h.root]; exact h.slot

theorem Checked.initial (h : Checked st q) :
    stepActOf st .int (first (shift q)).resolved (fun _ => none) false =
      .ok (Ta.ret (Tm.intLit (number q))) :=
  Constants.initial (x := ident "LIMIT" 182) (sp := ⟨182,187⟩)
    (path := path "Cell" 168) (field := ident "value" 175) (loc := ⟨168,189⟩)
    (outer := ⟨166,191⟩) (num := (limit q).value.sp) (b := limit q)
    h.plain h.tables h.slots (.head _) rfl h.record h.slot rfl rfl h.init h.literal

theorem Marks.source {cx : Cx} (h : Marks cx q) (k : Nat) :
    Source (atoms q) (constants q) cx (k+6) (hues (shift q)).value (.labels 0 [1,0]) [] :=
  .labels h.set h.layout (.cons h.shared (.cons h.red (.nil ⟨color (shift q),.tail _ (.head _),rfl⟩)))

theorem Checked.coverage (h : Checked st q) :
    ValueCoverage (input st q) (atoms q) (constants q) (uses st q) := by
  let tests := fun r : Ref => if r.key == "Cell::allowed" then [direct st q,through st q] else []
  refine ⟨fun _ => [],[setter st q],[],tests,?_,?_,?_,?_,rfl⟩
  · intro b mem
    simp only [constants,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨.number (number q),rfl,rfl,.number h.rootLiteral⟩
    · exact ⟨.labels 0 [1,0],rfl,h.rootSet.layout,h.rootSet.source 994⟩
  · refine ⟨_,_,rfl,Walk.field (k := 994) (v := .number (number q)) h.record h.slot ?_⟩
    exact Source.ref (k := 990) (b := limit q) (.head _) rfl h.init (.number h.literal)
  · exact ⟨_,_,rfl,.receiver⟩
  · intro r mem
    simp only [Input.predicates,input,safe,items,Option.map_some,Option.getD_some,
      Option.map_none,Option.getD_none,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · refine .tail (.equal (k := 995) (xs := [direct st q]) (ys := [through st q])
        (.leaf (.ref (b := hues (shift q)) (.tail _ (.head _)) rfl h.lhs (h.lhsSet.source 986)))
        (.call (k := 990) h.call h.fn h.sig h.result rfl rfl rfl rfl rfl rfl
          (.leaf (.ref (b := hues (shift q)) (.tail _ (.head _)) rfl h.rhs (h.rhsSet.source 980))))
        ?_ ?_)
      · change bvAt (testCx st) ⟨262,266⟩ = none
        have ty : (testCx st).tyAtRec 0 ⟨262,266⟩ = some (.set (.def_ 0)) := h.lhs.type
        rw [bvAt]; erw [ty]; change (match Front.lay st Front.layDepth (.set (.def_ 0)) with
          | some (.bv s w) => some (s,w) | _ => none) = _
        erw [h.rootSet.layout]
      · change bvAt (testCx st) ⟨270,278⟩ = none
        rw [bvAt]; erw [h.result]; change (match Front.lay st Front.layDepth (.set (.def_ 0)) with
          | some (.bv s w) => some (s,w) | _ => none) = _
        erw [h.rootSet.layout]
    · exact .bind (xs := []) (ys := []) (.leaf (.flag h.bit))
        (.localName (y := "shadow.LIMIT") h.localName h.localType rfl)

theorem Checked.reads (h : Checked st q) : ConstantReads st (constants q) (uses st q) :=
  collect h.plain h.tables h.slots h.coverage

end Pipeline.Surface.Tr.Fragment.Whole.Records.Constants.Siblings
