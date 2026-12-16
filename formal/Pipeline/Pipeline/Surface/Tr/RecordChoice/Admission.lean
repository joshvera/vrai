import Pipeline.Surface.Tr.RecordChoice.Model

/-! Experimental #248. Recover the plan from recorded sites, including
the field order and each bound. No model, method or field names are fixed. -/
namespace Pipeline.Surface.Tr.RecordChoice
open _root_.Surface TypedTLA

def literal (st : Check.St) (key : String) :
    Option { v : Int × Span // toString v.1 = key ∧ Literal st v.1 v.2 } := do
  match got : st.boundExprs.get? key with
  | some (.mk (.int n) s,0,false) =>
    if eq : toString n = key then
      let pl ← plain (boundCx st) s
      let sc ← scalar (boundCx st) s
      return ⟨(n,s),eq,by rw [← eq] at got; exact ⟨got,pl.down,sc.down⟩⟩
    else none
  | _ => none

def layout (st : Check.St) :
    Option { r : Nat × RangeState.Bounds × RangeState.Bounds // Ranges st r.1 r.2.1 r.2.2 } := do
  match state : st.stateTy, clear : st.opaqueTys with
  | some (.def_ id), [] =>
    match slot : st.types[id]?, unit : st.typeUnits[id]? with
    | some ⟨owner,.struct [⟨x,.range l u⟩,⟨y,.range m n⟩]⟩, some 0 =>
      if unique : x ≠ y then
        let a ← literal st l
        let b ← literal st u
        let c ← literal st m
        let d ← literal st n
        let first : RangeState.Bounds := ⟨owner,x,a.val.1,b.val.1,a.val.2,b.val.2⟩
        let last : RangeState.Bounds := ⟨owner,y,c.val.1,d.val.1,c.val.2,d.val.2⟩
        have decl : st.types[id]? = some ⟨owner,.struct (pairOf id first last).fields⟩ := by
          simp only [pairOf,Pair.fields,column,Column.field,first,last,
            a.property.1,b.property.1,c.property.1,d.property.1]
          exact slot
        return ⟨(id,first,last),⟨unique,clear,decl,unit,state⟩,
          a.property.2,b.property.2,c.property.2,d.property.2⟩
      else none
    | _, _ => none
  | _, _ => none

def resolve (st : Check.St) (p : Path) (s : Span) :
    Option { r : Ref // r.expr = .mk (.path p) s ∧ Found st r } :=
  match hit : st.resAt.get? (0,p.span.lo,p.span.hi) with
  | some (.fn key) =>
    match decl : st.fnDefs.get? key with
    | some (f,0) => some ⟨⟨p,s,key,f⟩,rfl,hit,decl⟩
    | _ => none
  | _ => none

def takesState (r : Ref) : Evidence (Receiver r) :=
  match recv : r.fn.selfParam, params : r.fn.params with
  | some ⟨.move,s⟩, [] => some ⟨⟨s,recv,params⟩⟩
  | _, _ => none

def derive (st : Check.St) : Option (Input st) := do
  match entries : st.model.entries, no : st.effects with
  | [.set ⟨i,ik⟩ (.mk (.path ip) ir) isite,
     .set ⟨j,jk⟩ (.mk (.path jp) jr) jsite,
     .set ⟨k,kk⟩ (.mk (.seq [.mk (.path kp) kr]) seq) ksite], [] =>
    if names : i = "init" ∧ j = "next" ∧ k = "invariants" then
      let r ← layout st
      let f ← resolve st ip ir
      let g ← resolve st jp jr
      let h ← resolve st kp kr
      let p : Plan := ⟨r.val.1,r.val.2.1,r.val.2.2,f.val,g.val,h.val,ik,isite,jk,jsite,kk,ksite,seq⟩
      have eq : st.model.entries = p.entries := by
        simp only [entries,p,Plan.entries,names.1,names.2.1,names.2.2,
          f.property.1,g.property.1,h.property.1]
      let move ← takesState g.val
      let safe ← takesState h.val
      let start ← initial p.pair (p.first.cx st false) p.first.fn.body
      let steps ← successor p.pair (p.move.cx st true) p.move.fn.body
      let pred ← invariant p.pair (p.safe.cx st true) p.safe.fn.body
      return ⟨p,start.val,steps.val,pred.val,eq,no,r.property,f.property.2,g.property.2,
        h.property.2,move.down,safe.down,start.property,steps.property,pred.property⟩
    else none
  | _, _ => none

end Pipeline.Surface.Tr.RecordChoice
