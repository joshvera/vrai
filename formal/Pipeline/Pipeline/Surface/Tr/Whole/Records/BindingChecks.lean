import Pipeline.Surface.Tr.Whole.Records.AtomFrame
import Surface.Json

/-! Shared executable observations for the two inline binding censuses. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BindingChecks
open _root_.Surface

def agrees (st : Check.St) (f : SourceFile) (mo : ModelItem) : Bool :=
  st.units[0]?.map (·.path) == some f.path && st.units[0]!.pre == "" &&
    st.model.name == mo.name && st.model.span == mo.span &&
    st.model.entries.map encModelEntry == mo.entries.map encModelEntry

def plain (st : Check.St) :=
  st.effects.isEmpty && st.opaqueTys.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty

def tables (st : Check.St) (ds : List Atoms.Binding) : Bool := Id.run do
  unless st.atomBases.isEmpty do return false
  for d in ds do
    let some (.def_ id) := st.names.get? d.ty.text | return false
    let some ⟨n,.atoms labels⟩ := st.types[d.id]? | return false
    unless id == d.id && st.typeUnits[id]? == some 0 && n == d.ty.text &&
        labels == d.labels do return false
    for x in d.labels do
      unless st.atoms.get? x == some (Atoms.occurrences ds x) do return false
  return true

def inventory (f : SourceFile) (st : Check.St) (ds : List Atoms.Binding) : Bool :=
  let keys := ds.map (·.ty.text)
  let encode := fun (x : Nat × Atoms.Entry) => (x.1,encModelEntry x.2)
  !ds.isEmpty && keys.eraseDups == keys && keys.mergeSort == (Atoms.declarations f).mergeSort &&
    (ds.map (·.id)).eraseDups == ds.map (·.id) &&
    (Atoms.bindings st.model.entries).map encode == ds.map (fun d => encode d.entry) &&
    tables st ds

def installed (st : Check.St) (r : Whole2.Ref) : Bool := Id.run do
  let some (.fn k) := st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) | return false
  let some (fn,u) := st.fnDefs.get? k | return false
  return k == r.key && u == r.unit && encFnItem fn == encFnItem r.decl

def observedSite (g : Graph) (st : Check.St) (action : Bool)
    (p : _root_.Surface.Path) : Bool := Id.run do
  let [owner,member] := p.segments | return false
  let some (.fn key) := st.resAt.get? (0,p.span.lo,p.span.hi) | return false
  let some (fn,u) := st.fnDefs.get? key | return false
  let some f := g.files[u]? | return false
  unless fn.name.text == member.text && (!action || fn.kind == .action) do return false
  return f.ast.items.any fun
    | .impl i => i.ty.text == owner.text && i.items.any (fun x => encFnItem x == encFnItem fn)
    | _ => false

def domains (st : Check.St) (f : SourceFile) : Bool := Id.run do
  let mut ds := []
  for (pos,e) in Atoms.bindings st.model.entries do
    let .atoms ty xs sp := e | return false
    let some (.def_ id) := st.names.get? ty.text | return false
    ds := ds ++ [⟨pos,ty,xs,sp,id⟩]
  return inventory f st ds

def settingsOK (g : Graph) (st : Check.St) (es : List Atoms.Entry) : Bool := Id.run do
  unless plain st do return false
  for e in es do
    let .set k v _ := e | return false
    match k.text,v with
    | "deadlock",.mk (.bool _) _ => pure ()
    | "init",.mk (.path p) _ | "next",.mk (.path p) _ =>
      unless observedSite g st true p do return false
    | "invariants",.mk (.seq xs) _ | "constraints",.mk (.seq xs) _ =>
      for x in xs do
        let .mk (.path p) _ := x | return false
        unless observedSite g st false p do return false
    | _,_ => return false
  return true

end Pipeline.Surface.Tr.Fragment.Whole.Records.BindingChecks
