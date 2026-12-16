import Pipeline.Surface.Tr.Whole.Records.Bodies
import Pipeline.Surface.Tr.FragmentWitness

/-! The first declaration in whole_records.spock is deliberately unrelated.
The same predicate occurs twice, with different reference spans. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Example
open _root_.Surface
open Witness (ident path ty)
open Whole2 (Ref)

def start : SFn :=
  ⟨false,.action,ident "start" 96,none,[],ty "Cell" 107,
    .mk [] (.mk (.struct (path "Cell" 114) []
      (writes (ident "count" 136) (ident "enabled" 121) ⟨143,144⟩ ⟨130,134⟩ true) none)
      ⟨114,146⟩) ⟨112,148⟩,⟨89,148⟩,[]⟩

def keep : SFn :=
  ⟨false,.action,ident "keep" 160,Witness.receiver 165,[],ty "Cell" 174,
    .mk [] (.mk .selfValue ⟨181,185⟩) ⟨179,187⟩,⟨153,187⟩,[]⟩

def yes : SFn :=
  ⟨false,.fn,ident "yes" 195,Witness.receiver 199,[],ty "Bool" 208,
    .mk [] (.mk (.bool true) ⟨215,219⟩) ⟨213,221⟩,⟨192,221⟩,[]⟩
def no : SFn :=
  ⟨false,.fn,ident "no" 229,Witness.receiver 232,[],ty "Bool" 241,
    .mk [] (.mk (.bool false) ⟨248,253⟩) ⟨246,255⟩,⟨226,255⟩,[]⟩

def site (f : SFn) (lo hi : Nat) (k : Nat := 0) : Ref :=
  ⟨ident "Cell" lo,ident f.name.text (lo+6),⟨lo,hi⟩,⟨lo,hi⟩,⟨k,k+4⟩,⟨k,hi+1⟩,f,0,
    "Cell::" ++ f.name.text⟩

def input (st : Check.St) (decl : StructItem) : Input :=
  ⟨st,0,1,decl,[⟨"count",.nat⟩,⟨"enabled",.bool⟩],PairTy,site start 281 292 274,
    site keep 301 311 294,
    some ⟨⟨353,364⟩,⟨367,388⟩,⟨353,389⟩,[site no 368 376,site yes 378 387]⟩,
    some ⟨⟨394,404⟩,⟨407,439⟩,⟨394,440⟩,[site yes 408 417,site no 419 427,site yes 429 438]⟩,
    some ⟨⟨445,453⟩,⟨456,461⟩,⟨445,462⟩,false⟩⟩

variable {st : Check.St} {decl : StructItem} {g : _root_.Surface.Graph}

theorem covered (v : Valid FromSpec g "demo" (input st decl))
    (ty : ((input st decl).init.cx st).tyAtRec 0 ⟨114,146⟩ = some (.def_ 1))
    (num : ((input st decl).init.cx st).tyAtRec 0 ⟨143,144⟩ = some .nat) :
    Covered counters (input st decl) := by
  have l : Counter st 1 0 (st.units[0]!.pre ++ decl.name.text) "count" "enabled" :=
    ⟨v.slot,v.state,v.home,v.plain.clear⟩
  refine ⟨.counter l rfl,?_,⟨v.plain,⟨181,185⟩,⟨165,169⟩,⟨179,187⟩,rfl,rfl,rfl⟩,?_⟩
  · exact ⟨_,path "Cell" 114,ident "count" 136,ident "enabled" 121,⟨143,144⟩,⟨130,134⟩,
      true,⟨114,146⟩,⟨112,148⟩,rfl,l,v.plain,by decide,rfl,rfl,rfl,ty,num⟩
  · intro r mem
    simp only [Input.predicates,input,items,Option.map_some,Option.getD_some,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨v.plain,_,⟨⟨199,203⟩,⟨213,221⟩,rfl,rfl,rfl⟩,.literal true ⟨215,219⟩⟩
      | exact ⟨v.plain,_,⟨⟨232,236⟩,⟨246,255⟩,rfl,rfl,rfl⟩,.literal false ⟨248,253⟩⟩

theorem missing (deleted : st.resAt.get? (0,429,438) = none) :
    ¬Valid FromSpec g "demo" (input st decl) := by
  intro v
  have hit := (v.installed (site yes 429 438)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).site
  change st.resAt.get? (0,429,438) = some _ at hit
  rw [deleted] at hit
  contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.Example
