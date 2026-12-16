import Pipeline.Surface.Tr.Whole.Records.AtomChoice

/-! The two source siblings and the recording facts used by the proof.
Peer is bound first but declared second. Both types contain "shared". -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.AtomChoice
open _root_.Surface
open Witness (ident)
open Whole2 (Ref)

def name (q : Bool) := if q then "large" else "small"

def model (q : Bool) : ModelItem :=
  let o := shift q
  ⟨ident (name q) (if q then 378 else 209),none,
    [(peer q).entry.2,(color q).entry.2,(first o).entry "init",(later o).entry "next"] ++
      group "invariants" (safe o) ++ Whole2.flags (flag q),
    if q then ⟨372,568⟩ else ⟨203,371⟩⟩

def file : SourceFile := ⟨"scripts/whole_atoms.spock",some "whole_atoms",⟨[
  .type ⟨ident "Color" 5,[],.atoms,⟨0,11⟩⟩,.type ⟨ident "Peer" 17,[],.atoms,⟨12,22⟩⟩,
  .struct cell,.impl {
    ty := ident "Cell" 56, typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [], span := ⟨51,202⟩, items := [start,keep,test] },
  .model (model false),.model (model true)]⟩⟩
def graph : Graph := ⟨file.path,"scripts",["small","large"],[("small",none),("large",none)],[file]⟩
def refs (p : Input) := p.init :: p.next :: p.predicates

structure Checked (st : Check.St) (q : Bool) : Prop extends Sites st q where
  checked : Check.checkModel graph (name q) true = .ok st
  identity : Identity st file (model q)
  entries : st.model.entries = (model q).entries
  root : st.units[0]!.pre = ""
  sites : ∀ r ∈ refs (input st q),
    st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) = some (.fn r.key) ∧
    st.fnDefs.get? r.key = some (r.decl,r.unit)

variable {st : Check.St} {q : Bool}

private theorem installed (h : Checked st q) (r : Ref) (mem : r ∈ refs (input st q)) :
    Installed graph st r := by
  refine ⟨?_,(h.sites r mem).1,(h.sites r mem).2⟩
  simp only [refs,Input.predicates,input,safe,items,Option.map_some,Option.getD_some,
    Option.map_none,Option.getD_none,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  all_goals refine ⟨file,ident "Cell" 56,rfl,?_,rfl,rfl⟩
  all_goals first
    | exact .head _
    | exact .tail _ (.head _)
    | exact .tail _ (.tail _ (.head _))

theorem Checked.frame (h : Checked st q) :
    FromAtoms (bindings q) graph (name q) (input st q) := by
  refine ⟨rfl,h.root,?_,⟨file,model q,rfl,rfl,?_,rfl,rfl,h.identity,h.entries,?_⟩,
    ?_,?_,by simp [bindings],?_,?_,h.tables⟩
  · cases q <;> decide
  · cases q <;> rfl
  · exact List.Perm.swap "Peer" "Color" []
  · cases q <;> decide
  · cases q <;> decide
  · change Atoms.bindings st.model.entries = _
    rw [h.entries]; cases q <;> rfl
  · change Atoms.requests st.model.entries = _
    rw [h.entries]; cases q <;> rfl

theorem Checked.valid (h : Checked st q) :
    Valid (FromAtoms (bindings q)) graph (name q) (input st q) := by
  have i := installed h (input st q).init (.head _)
  have n := installed h (input st q).next (.tail _ (.head _))
  refine ⟨h.frame,h.checked,⟨file,rfl⟩,h.plain,⟨i.source,rfl,i.site,i.table⟩,
    ⟨n.source,rfl,n.site,n.table⟩,⟨file,rfl,.tail _ (.tail _ (.head _))⟩,rfl,rfl,
    h.state,?_,h.home,fun r mem => installed h r (.tail _ (.tail _ mem))⟩
  change st.types[2]? = some ⟨st.units[0]!.pre ++ "Cell",_⟩
  rw [h.root]; exact h.slot

theorem Checked.translated (h : Checked st q) :
    ∃ t, accept graph (name q) = .ok t ∧ Retains (input st q) t ∧
      AtomDomains st (bindings q) ∧ t.model.M.init = (action q).a ∧
      t.invNames = ["yes","yes"] ∧ t.model.M.deadlock = !q := by
  obtain ⟨t,_,_,ok,_,_,kept,dom⟩ := atomsComplete sound h.valid h.covered
  refine ⟨t,ok,kept,dom,?_⟩
  obtain ⟨gen,cs,isafe,a,b,pf,⟨_,types⟩,hit,_,_,_,rfl⟩ := kept
  have eq : a = action q := Except.ok.inj (hit.symm.trans h.initial)
  have empty : gen = none := Except.ok.inj (types.symm.trans h.generated)
  subst a gen
  exact ⟨rfl,rfl,by change (input st q).deadlock = !q; cases q <;> rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.AtomChoice

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Atoms
open _root_.Surface
variable {ds : List Binding} {g : Graph} {m : String} {p : Input} {st : Check.St} {d : Binding}

theorem rejectsMissing (mem : d ∈ ds) (absent : d.entry ∉ bindings p.st.model.entries) :
    ¬ FromAtoms ds g m p := by
  intro h
  rw [h.inventory] at absent
  exact absent (List.mem_map_of_mem mem)

theorem rejectsConstant {x e sp} (extra : _root_.Surface.ModelEntry.const x e sp ∈ p.st.model.entries) :
    ¬ FromAtoms ds g m p := by
  intro h
  have keep : _root_.Surface.ModelEntry.const x e sp ∈ requests p.st.model.entries :=
    List.mem_filter.mpr ⟨extra,rfl⟩
  rw [h.rest] at keep
  unfold Input.entries Input.actions Input.requests at keep
  cases hc : p.constraints <;> cases hi : p.invariants <;> cases hf : p.flag <;>
    simp [hc,hi,hf,group,Whole2.flags,Whole2.Ref.entry] at keep

theorem rejectsPermutation (mem : d ∈ ds) {ls : List String}
    (perm : d.labels.Perm ls) (moved : d.labels ≠ ls)
    (slot : st.types[d.id]? = some ⟨d.ty.text,.atoms ls⟩) :
    d.labels.length = ls.length ∧ ¬ Tables st ds := by
  refine ⟨perm.length_eq,fun h => moved ?_⟩
  simpa using ((h.slot d mem).labels.symm.trans slot)

theorem rejectsType (mem : d ∈ ds) {id} (wrong : id ≠ d.id)
    (site : st.names.get? d.ty.text = some (.def_ id)) : ¬ Tables st ds := by
  intro h
  exact wrong (by simpa using site.symm.trans (h.slot d mem).name)

theorem rejectsIndex (mem : d ∈ ds) {x} (label : x ∈ d.labels)
    (wrong : st.atoms.get? x ≠ some (occurrences ds x)) : ¬ Tables st ds :=
  fun h => wrong (h.index d mem x label)

end Pipeline.Surface.Tr.Fragment.Whole.Records.Atoms

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.AtomChoice
open _root_.Surface
variable {st : Check.St} {q : Bool} {t : TFull}

theorem rejectsBinder (wrong : (cx st).patTyRec 0 ⟨96,97⟩ = some (.def_ 1)) :
    ¬ Sites st q := by
  intro h
  have pat := h.pat
  rw [wrong] at pat
  simp at pat

theorem rejectsTruncated (h : Checked st true)
    (ok : accept graph (name true) = .ok t) (short : t.model.M.init = (action false).a) : False := by
  obtain ⟨u,actual,_,_,init,_⟩ := h.translated
  have same := Except.ok.inj (ok.symm.trans actual)
  subst u
  have different : (action true).a ≠ (action false).a := by decide
  exact different (init.symm.trans short)

end Pipeline.Surface.Tr.Fragment.Whole.Records.AtomChoice
