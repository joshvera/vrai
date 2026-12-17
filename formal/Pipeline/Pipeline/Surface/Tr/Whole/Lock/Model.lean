import Pipeline.Surface.Tr.Whole.Lock.Predicate
import Pipeline.Surface.Tr.Whole.Lock.Next
import Pipeline.Surface.Tr.Whole.Selection

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)


open Preservation

variable {st : Check.St} {decl : StructItem} {g : _root_.Surface.Graph}

/-- The selected source and the checker identify the same model and spec. -/
structure Selected (g : _root_.Surface.Graph) (st : Check.St) (decl : StructItem)
    (file : SourceFile) (mo : ModelItem) (s : SpecItem) (q : _root_.Surface.Path) : Prop where
  selection : Selection g "two_procs" file mo s
  identity : Identity st file mo
  base : mo.base = none
  ref : one q = some s.name.text
  entries : ∃ loc, mo.entries = .spec q loc :: (input st decl).requests
  model : st.model.entries = mo.entries
  lookup : (Check.findSpec q).run { st with cur := 0 } = .ok ((s,0),{ st with cur := 0 })
  actions : s.entries = (input st decl).actions

def frame (g : _root_.Surface.Graph) (name : String) (p : Input) :=
  name = "two_procs" ∧ p = input p.st p.record ∧ ∃ f m s q, Selected g p.st p.record f m s q

theorem frameSound : FrameSound frame := by
  have expand : ∀ {g m p}, frame g m p → FromSpec g m p := by
    rintro g m p ⟨_,eq,f,mo,s,q,h⟩
    obtain ⟨loc,e⟩ := h.entries
    rw [eq]
    exact ⟨q,loc,s,h.model.trans e,h.lookup,h.actions⟩
  exact ⟨fun h => fromSpec.expand (expand h),fun h => fromSpec.active (expand h)⟩

def Evidence (p : Input) := p = input p.st p.record ∧ Sites p.st
def grammar : Grammar := ⟨Evidence,Evidence,Evidence,fun p r => Evidence p ∧ r = invRef⟩

private theorem initialBlock (st : Check.St) (r : Whole2.Ref) (e : SExpr) (sp : Span)
    (body : r.decl.body = .mk [] e sp) :
    stepActOf st State r.resolved Closed false =
      trBlockA 1000 .empty Closed (r.cx st) _ (Alg.act .empty State) (Out.top State) [] e := by
  unfold stepActOf stepIn Whole2.Ref.resolved
  generalize (1000 : Nat) = fuel
  simp only [Bool.false_eq_true,↓reduceIte,pure,Except.pure,Bind.bind,Except.bind,body]
  rfl

private theorem predicateBlock {r : Whole2.Ref} {e : SExpr} (h : Sites st) (recvr : Receiver r e) :
    statePredFn st State (fun _ => none) r.resolved =
      trBlockAt 1000 .empty Env (r.caller st) .bool [] e := by
  have checked := recvr.checked h.plain
  obtain ⟨_,_,self,params,body⟩ := recvr
  unfold Whole2.Ref.cx at checked
  simp only [statePredFn,Whole2.Ref.resolved,self,params,body,checked]
  rfl

theorem Sites.first (h : Sites st) :
    stepActOf st State initRef.resolved Closed false = .ok initAct := by
  rw [initialBlock _ initRef initBody ⟨429,491⟩ rfl]
  exact h.initBlock (k := 987)

theorem Sites.next (h : Sites st) :
    stepActOf st State nextRef.resolved Env true = .ok nextAct := by
  have recvr : Receiver nextRef choice := ⟨⟨932,936⟩,⟨947,991⟩,rfl,rfl,rfl⟩
  have checked := recvr.checked h.plain
  obtain ⟨_,_,_,_,body⟩ := recvr
  rw [Whole2.Ref.resolved,ChoiceBridge.stepActOf_receiver_block _ _ checked body]
  exact h.nextBlock (k := 975)

theorem Sites.inv (h : Sites st) :
    statePredFn st State (fun _ => none) invRef.resolved = .ok invTerm := by
  have recvr : Receiver invRef assertion := ⟨⟨1152,1156⟩,⟨1166,1326⟩,rfl,rfl,rfl⟩
  rw [predicateBlock h recvr]
  exact h.predicate (k := 967)

theorem sound : Sound grammar := by
  constructor
  · rintro p ⟨eq,h⟩
    rw [eq]
    refine ⟨some generated,?_,h.range⟩
    change stateOf p.st = .ok (.def_ 1,State)
    simp only [stateOf,h.state,h.lay]; rfl
  · rintro p ⟨eq,h⟩; rw [eq]; exact ⟨initAct,h.first⟩
  · rintro p ⟨eq,h⟩; rw [eq]; exact ⟨nextAct,h.next⟩
  · rintro p r ⟨⟨eq,h⟩,rfl⟩; rw [eq]; exact ⟨invTerm,h.inv⟩

theorem missingStep (absent : st.resAt.get? (0,976,980) = none) : ¬ Sites st := by
  intro h
  have hit := h.res 976 980 (some (.fn "State::step")) rfl
  rw [absent] at hit
  contradiction

theorem selected (v : Valid frame g "two_procs" (input st decl)) :
    ∃ f mo s, select? g "two_procs" = some (f,mo,s) ∧ Identity st f mo := by
  obtain ⟨_,_,f,mo,s,q,h⟩ := v.frameEvidence
  obtain ⟨loc,entries⟩ := h.entries
  have refs : references mo = [q] := by rw [references,entries]; rfl
  exact ⟨f,mo,s,h.selection.resolve refs h.ref,h.identity⟩

/-- A source and recording-checker instance fixes the entire typed output,
including the generated invariant before lock_inv and default deadlock checking. -/
theorem admitted (v : Valid frame g "two_procs" (input st decl)) (h : Sites st) :
    ∃ t, Front.run g "two_procs" = .ok st ∧ trFull st = .ok t ∧
      accept g "two_procs" = .ok t ∧ t.model.S = State ∧ t.model.M.Typed t.model.S ∧
      ∃ ok, t = result (input st decl) (some generated) [] [invTerm] initAct nextAct ok := by
  have ev : Evidence (input st decl) := ⟨rfl,h⟩
  have covered : Covered grammar (input st decl) := by
    refine ⟨ev,ev,ev,?_⟩
    intro r mem
    change r ∈ [invRef] at mem
    exact ⟨ev,List.mem_singleton.mp mem⟩
  obtain ⟨t,front,tr,hit,ty,typed,gen,cs,isafe,a,b,ok,layout,first,next,ac,ai,eq⟩ :=
    complete frameSound sound v covered
  refine ⟨t,front,tr,hit,ty,typed,?_⟩
  have eg := Except.ok.inj (layout.2.symm.trans h.range)
  have ea := Except.ok.inj (first.symm.trans h.first)
  have eb := Except.ok.inj (next.symm.trans h.next)
  subst gen a b
  change Aligned st State [] cs at ac
  change Aligned st State [invRef] isafe at ai
  cases ac
  cases ai with
  | cons _ pred rest =>
    cases rest
    cases Except.ok.inj (h.inv.symm.trans pred)
    exact ⟨ok,eq⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
