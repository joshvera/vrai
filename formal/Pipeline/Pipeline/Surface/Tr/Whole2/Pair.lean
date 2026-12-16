import Pipeline.Surface.Tr.Whole2.Composition

/-! Two models select different imported specs and different mixed-record
constructors. Only one writes in declaration order. -/

namespace Pipeline.Surface.Tr.Fragment.Whole2.Pair
open _root_.Surface Preservation MixedLayout
open Witness (ident path ty)

def decl : StructItem :=
  ⟨ident "Cell" 7,[],[⟨ident "enabled" 14,ty "Bool" 23,⟨14,27⟩⟩,
    ⟨ident "count" 29,ty "Int" 36,⟨29,39⟩⟩],[],⟨0,41⟩⟩

def onWrites : IntLayout.Entries :=
  [(ident "count" 90,some (.mk (.int 0) ⟨97,98⟩)),
   (ident "enabled" 100,some (.mk (.bool true) ⟨109,113⟩))]
def offWrites : IntLayout.Entries :=
  [(ident "enabled" 154,some (.mk (.bool false) ⟨163,168⟩)),
   (ident "count" 170,some (.mk (.int 7) ⟨177,178⟩))]

def beginCell : SFn :=
  ⟨false,.action,ident "begin" 65,none,[],ty "Cell" 76,
   .mk [] (.mk (.struct (path "Cell" 83) [] onWrites none) ⟨83,115⟩) ⟨81,117⟩,⟨58,117⟩,[]⟩
def reset : SFn :=
  ⟨false,.action,ident "reset" 129,none,[],ty "Cell" 140,
   .mk [] (.mk (.struct (path "Cell" 147) [] offWrites none) ⟨147,180⟩) ⟨145,182⟩,⟨122,182⟩,[]⟩
def keep : SFn :=
  ⟨false,.action,ident "keep" 194,Witness.receiver 199,[],ty "Cell" 208,
   .mk [] (.mk .selfValue ⟨215,219⟩) ⟨213,221⟩,⟨187,221⟩,[]⟩

def site (fn : SFn) (k lo hi : Nat) : Ref :=
  ⟨ident "Cell" lo,ident fn.name.text (lo+6),⟨lo,hi⟩,⟨lo,hi⟩,⟨k,k+4⟩,⟨k,hi+1⟩,fn,1,
    "cell::Cell::" ++ fn.name.text⟩

def plan (on : Bool) : Plan :=
  ⟨if on then site beginCell 238 245 256 else site reset 296 303 314,
   if on then site keep 258 265 275 else site keep 316 323 333,
   if on then none else some ⟨⟨80,88⟩,⟨91,96⟩,⟨80,97⟩,false⟩,
   ⟨"cell::Cell",[],[("enabled",.bool),("count",.int)]⟩⟩

def spec (on : Bool) : SpecItem :=
  ⟨if on then ident "normal" 229 else ident "alternate" 284,(plan on).actions,
    if on then ⟨224,278⟩ else ⟨279,336⟩⟩
def picked (on : Bool) : _root_.Surface.Path :=
  if on then ⟨[ident "cell" 28,ident "normal" 34],⟨28,40⟩⟩
  else ⟨[ident "cell" 63,ident "alternate" 69],⟨63,78⟩⟩
def atSpec (on : Bool) : Span := if on then ⟨21,41⟩ else ⟨56,79⟩
def model (on : Bool) : ModelItem :=
  ⟨if on then ident "on" 16 else ident "off" 50,none,
   .spec (picked on) (atSpec on) :: flags (plan on).flag,if on then ⟨10,43⟩ else ⟨44,99⟩⟩

def cell : SourceFile :=
  ⟨"cell.spock",some "cell",⟨[.struct decl,.impl {
    ty := ident "Cell" 47, typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [], span := ⟨42,223⟩, items := [beginCell,reset,keep] },
    .spec (spec true),.spec (spec false)]⟩⟩
def root : SourceFile :=
  ⟨"suite.spock",some "suite",⟨[.use ⟨⟨[],ident "cell" 4,⟨4,8⟩⟩,none,.path,[],⟨0,9⟩⟩,
    .model (model true),.model (model false)]⟩⟩
def graph : Graph := ⟨root.path,".",["on","off"],[("off",none),("on",none)],[root,cell]⟩
def job (on : Bool) : Job Plan := ⟨graph,(model on).name.text,plan on⟩

def kinds : Kinds := fun x => if x = "enabled" then .bool else .int
def keys := ["enabled","count"]
def assign (b : Bool) (n : Int) : Assignment kinds := fun x => by
  unfold kinds
  split
  · exact b
  · exact n

structure Tables (b : Bool) (st : Check.St) : Prop where
  plain : NamedLt.Plain st
  entries : st.model.entries = (model b).entries
  lookup : (Check.findSpec (picked b)).run { st with cur := 0 } =
    .ok ((spec b,1),{ st with cur := 0 })
  init : st.fnDefs.get? (plan b).init.key = some ((plan b).init.decl,1)
  next : st.fnDefs.get? (plan b).next.key = some (keep,1)
  initRef : let x := (plan b).init
            st.resAt.get? (1,x.pathSpan.lo,x.pathSpan.hi) = some (.fn x.key)
  nextRef : let x := (plan b).next
            st.resAt.get? (1,x.pathSpan.lo,x.pathSpan.hi) = some (.fn x.key)
  pre : st.units[1]!.pre = "cell::"
  state : st.stateTy = some (.def_ 0)
  slot : st.types[0]? = some ⟨"cell::Cell",.struct [⟨"enabled",.bool⟩,⟨"count",.int⟩]⟩
  unit : st.typeUnits[0]? = some 1
  construct : ((plan b).init.cx st).tyAtRec 1 (if b then ⟨83,115⟩ else ⟨147,180⟩) = some (.def_ 0)
  number : ((plan b).init.cx st).tyAtRec 1 (if b then ⟨97,98⟩ else ⟨177,178⟩) = some .int
  flag : ((plan b).init.cx st).tyAtRec 1 (if b then ⟨109,113⟩ else ⟨163,168⟩) = some .bool

variable {b : Bool} {st : Check.St}

theorem init (t : Tables b st) : Initial (plan b) st 0 kinds keys := by
  cases b
  · refine ⟨path "Cell" 147,offWrites,⟨147,180⟩,⟨145,182⟩,assign false 7,rfl,rfl,rfl,
      t.construct,.refl _,?_⟩
    intro r mem
    simp only [offWrites,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_,rfl,.boolean (b := false) t.flag⟩
    · exact ⟨_,rfl,.number (n := 7) (by decide) t.number⟩
  · refine ⟨path "Cell" 83,onWrites,⟨83,115⟩,⟨81,117⟩,assign true 0,rfl,rfl,rfl,
      t.construct,.swap _ _ [],?_⟩
    intro r mem
    simp only [onWrites,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_,rfl,.number (n := 0) (by decide) t.number⟩
    · exact ⟨_,rfl,.boolean (b := true) t.flag⟩

theorem covered (run : Check.checkModel graph (job b).name true = .ok st) (t : Tables b st) :
    Covered (job b) := by
  have choice : Uses graph st (plan b) 1 := by
    apply Uses.named cell (spec b) (picked b) (atSpec b) rfl _ t.entries t.lookup rfl
    cases b
    · exact .tail _ (.tail _ (.tail _ (.head _)))
    · exact .tail _ (.tail _ (.head _))
  have selection : Selected (job b) st 1 := by
    refine ⟨⟨root,model b,rfl,?_,rfl,rfl,t.entries⟩,?_,run,t.plain,choice,?_,?_,?_,?_,?_⟩
    · cases b
      · exact .tail _ (.head _)
      · exact .head _
    · cases b
      · exact .tail _ (.head _)
      · exact .head _
    · cases b
      · exact ⟨⟨cell,ident "Cell" 47,rfl,.tail _ (.head _),rfl,rfl⟩,rfl,t.initRef,t.init⟩
      · exact ⟨⟨cell,ident "Cell" 47,rfl,.head _,rfl,rfl⟩,rfl,t.initRef,t.init⟩
    · cases b <;> exact ⟨⟨cell,ident "Cell" 47,rfl,.tail _ (.tail _ (.head _)),rfl,rfl⟩,
        rfl,t.nextRef,t.next⟩
    · cases b <;> change st.units[1]!.pre ++ "Cell" = "cell::Cell" <;> rw [t.pre] <;> rfl
    · cases b <;> exact ⟨rfl,rfl⟩
    · cases b <;> exact ⟨cell,decl,[],rfl,.head _,by simp,rfl⟩
  refine ⟨st,1,0,kinds,keys,selection,t.state,?_,
    ⟨by decide,rfl,t.slot,?_,by decide,?_⟩,init t,?_⟩
  · cases b <;> exact t.unit
  · change st.opaqueTys.contains 0 = false
    rw [t.plain.clear]; rfl
  · intro x mem
    simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> exact True.intro
  · cases b <;> exact ⟨⟨199,203⟩,_,⟨213,221⟩,rfl,rfl,rfl,.stay ⟨215,219⟩⟩

theorem both (h : ∀ b, ∃ st, Check.checkModel graph (job b).name true = .ok st ∧ Tables b st) :
    ∃ ts, [job true,job false].mapM Job.run = .ok ts ∧
      Job.Paired (Job.Exact Kept) [job true,job false] ts := by
  apply batch
  have ok (b : Bool) : Covered (job b) := by
    obtain ⟨_,run,t⟩ := h b
    exact covered run t
  intro j mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> exact ok _

end Pipeline.Surface.Tr.Fragment.Whole2.Pair
