import Pipeline.Surface.Tr.Whole.Records.AtomFrame
import Pipeline.Surface.Tr.Whole.Records.Example

/-! A typed choice over the model's Color domain, returned as the sole
field of Cell. The model determines both the labels and the domain size. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.AtomChoice
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Example (site)

def color (large : Bool) : Atoms.Binding :=
  let o := if large then 169 else 0
  ⟨1,ident "Color" (259+o),[ident "red" (268+o),ident "shared" (273+o)] ++
    (if large then [ident "blue" 450] else []),⟨254+o,if large then 456 else 281⟩,0⟩
def peer (large : Bool) : Atoms.Binding :=
  let o := if large then 169 else 0
  ⟨0,ident "Peer" (226+o),[ident "shared" (234+o),ident "other" (242+o)],⟨221+o,249+o⟩,1⟩
def bindings (q : Bool) := [peer q,color q]

def cell : StructItem :=
  ⟨ident "Cell" 30,[],[⟨ident "mark" 37,ty "Color" 43,⟨37,48⟩⟩],[],⟨23,50⟩⟩
def binder : SBinder := .mk (.mk (.path (path "x" 96)) ⟨96,97⟩)
  (.type (ty "Color" 99)) ⟨96,104⟩
def useX : SExpr := .mk (.path (path "x" 120)) ⟨120,121⟩
def writes : Families.Records.Entries := [(ident "mark" 114,some useX)]
def record : SExpr := .mk (.struct (path "Cell" 107) [] writes none) ⟨107,123⟩
def branch := _root_.Surface.AnyBody.block (.mk [] record ⟨105,125⟩)
def choice : SExpr := .mk (.any [binder] branch) ⟨92,125⟩
def start : SFn := ⟨false,.action,ident "start" 74,none,[],ty "Cell" 85,
  .mk [] choice ⟨90,127⟩,⟨67,127⟩,[]⟩
def keep : SFn := ⟨false,.action,ident "keep" 139,Witness.receiver 144,[],ty "Cell" 153,
  .mk [] (.mk .selfValue ⟨160,164⟩) ⟨158,166⟩,⟨132,166⟩,[]⟩
def test : SFn := ⟨false,.fn,ident "yes" 174,Witness.receiver 178,[],ty "Bool" 187,
  .mk [] (.mk (.bool true) ⟨194,198⟩) ⟨192,200⟩,⟨171,200⟩,[]⟩

def shift (q : Bool) := if q then 175 else 0
def first (o : Nat) := site start (293+o) (304+o) (286+o)
def later (o : Nat) := site keep (317+o) (327+o) (310+o)
def safe (o : Nat) : Option Group :=
  some ⟨⟨333+o,343+o⟩,⟨346+o,368+o⟩,⟨333+o,369+o⟩,
    [site test (347+o) (356+o),site test (358+o) (367+o)]⟩
def flag (q : Bool) : Option Whole2.Flag :=
  if q then some ⟨⟨549,557⟩,⟨560,565⟩,⟨549,566⟩,false⟩ else none

def fields : List Check.Field := [⟨"mark",.def_ 0⟩]
def input (st : Check.St) (q : Bool) : Input :=
  let o := shift q
  ⟨st,0,2,cell,fields,.atom,first o,later o,none,safe o,flag q⟩

def cx (st : Check.St) : Cx := (first 0).cx st
def inside (st : Check.St) := (cx st).bind "x"
abbrev Closed : TyEnv := fun _ => none
abbrev Body := Closed.extend "start.x" .atom
def chosen : Tm .empty Body .atom := ⟨.var "start.x",.var rfl⟩
def action (q : Bool) : Ta .empty Closed .atom :=
  Ta.oneOf "start.x" (Atoms.domain (color q)) (Ta.ret chosen)

structure Sites (st : Check.St) (q : Bool) : Prop where
  plain : NamedLt.Plain st
  tables : Atoms.Tables st (bindings q)
  state : st.stateTy = some (.def_ 2)
  slot : st.types[2]? = some ⟨"Cell",.struct fields⟩
  home : st.typeUnits[2]? = some 0
  pat : (cx st).patTyRec 0 ⟨96,97⟩ = some (.def_ 0)
  write : (inside st).tyAtRec 0 ⟨107,123⟩ = some (.def_ 2)
  read : (inside st).resAtRec 0 ⟨120,121⟩ = some (.local_ "x")

variable {st : Check.St} {q : Bool}

theorem Sites.meaning (h : Sites st q) : Atoms.Meaning st (color q) :=
  h.tables.meaning h.plain (.tail _ (.head _))

theorem Sites.layout (h : Sites st q) :
    Front.lay st Front.layDepth (.def_ 2) = some .atom := by
  rw [Front.layDepth,Front.lay]
  simp only [h.plain.clear,h.slot]
  change (do return Front.tupTy (← Front.layAll st 999 [.def_ 0])) = _
  rw [Front.layAll,Front.lay]
  have hit := (h.tables.slot (color q) (.tail _ (.head _))).labels
  change st.types[0]? = some _ at hit
  simp only [h.plain.clear,hit]
  rfl

theorem Sites.generated (h : Sites st q) :
    typeOkOf st (.def_ 2) .atom 0 = .ok none := by
  let c : Cx := {st,unit := 0,fn := "type_ok"}
  have leaf (v : SOpen .empty) : tyOk c 0 399 (.def_ 0) v = .ok none := by
    rw [tyOk]
    simp only [show c.st.opaqueTys = [] from h.plain.clear,
      show c.st.types[0]? = _ from (h.tables.slot (color q) (.tail _ (.head _))).labels]
    rfl
  have lay : c.lay (.def_ 0) = .ok .atom := by rw [Cx.lay]; erw [h.meaning.layout]; rfl
  change (do match ← tyOk c 0 400 (.def_ 2) (fun _ => Tm.var (Φ := .empty) "self") with
          | some p => return some (← p _)
          | none => return none) = _
  rw [tyOk]
  simp only [show c.st.types[2]? = _ from h.slot,show c.st.opaqueTys = [] from h.plain.clear,
    show c.st.typeUnits[2]? = some 0 from h.home,fields,List.map_cons,List.map_nil,
    List.mapM_cons,List.mapM_nil,List.zipIdx_cons,List.zipIdx_nil,lay,leaf]
  rfl

theorem Sites.construct (h : Sites st q) (k : Nat) :
    trBlockA (k+8) .empty Body (inside st) _ (Alg.act .empty .atom) (Out.top .atom) [] record =
      .ok (Ta.ret chosen) := by
  let c := inside st
  have row : Families.Records.Layout c ⟨107,123⟩ 2 "Cell" fields [.atom] := by
    refine ⟨h.plain.want _,by rw [Cx.checkTy]; erw [h.write]; rfl,?_,h.slot,?_⟩
    · rw [Cx.lay]; erw [h.layout]; rfl
    · have l : c.lay (.def_ 0) = .ok .atom := by rw [Cx.lay]; erw [h.meaning.layout]; rfl
      rw [fields,List.mapM_cons]; erw [l]; rfl
  have read : c.res ⟨120,121⟩ = .ok (.local_ "x") := by rw [Cx.res]; erw [h.read]; rfl
  have term : trDest (k+4) .empty Body c (.def_ 0) .atom useX = .ok chosen := by
    rw [trDest]
    erw [h.plain.want (c := c) useX.sp]
    change trAt (k+3) .empty Body c .atom useX = _
    rw [trAt.eq_def]
    simp only [useX,path,ident,tr,h.plain.want (c := c),trPath]
    erw [read]; rfl
  have hit := Families.Records.construct (gs := writes) row
    (.cons (.explicit (x := ident "mark" 114) rfl term) .nil) (path "Cell" 107) []
  rw [trBlockA.eq_def]
  change trA (k+7) .empty Body c _ (Alg.act .empty .atom) (Out.top .atom) record = _
  rw [trA.eq_def]
  change (do let a ← tr (k+6) .empty Body c record
             (Out.top (Φ := .empty) .atom).k Body a) = _
  rw [record,hit]; rfl

theorem Sites.initBlock (h : Sites st q) (k : Nat) :
    trBlockA (k+12) .empty Closed (cx st) _ (Alg.act .empty .atom) (Out.top .atom) [] choice =
      .ok (action q) := by
  let alg := Alg.act .empty .atom
  let out := Out.top (Φ := .empty) .atom
  have tail : trAny (k+9) .empty Body (inside st) _ alg out [] branch =
      .ok (Ta.ret chosen) := by rw [trAny.eq_def]; exact h.construct k
  have dom := h.meaning.binder (cx := cx st) rfl (sp := ⟨96,97⟩) h.pat
    (k+6) .empty Closed (ty "Color" 99)
  rw [trBlockA.eq_def]
  change trA (k+11) .empty Closed (cx st) _ alg out choice = _
  rw [trA.eq_def]
  change trAny (k+10) .empty Closed (cx st) _ alg out [binder] branch = _
  rw [trAny.eq_def]
  dsimp only [binder,mapsBinder]
  erw [dom]
  change (do return Ta.oneOf "start.x" (Atoms.domain (color q))
              (← trAny (k+9) .empty Body (inside st) _ alg out [] branch)) = _
  rw [tail]; rfl

-- Keep the production budget opaque while exposing the method wrapper.
private theorem entry (st : Check.St) (r : Whole2.Ref) (e : SExpr) (sp : Span)
    (body : r.decl.body = .mk [] e sp) :
    stepActOf st .atom r.resolved Closed false =
      trBlockA 1000 .empty Closed (r.cx st) _ (Alg.act .empty .atom) (Out.top .atom) [] e := by
  unfold stepActOf stepIn Whole2.Ref.resolved
  generalize (1000 : Nat) = fuel
  simp only [Bool.false_eq_true,↓reduceIte,pure,Except.pure,Bind.bind,Except.bind,body]
  rfl

theorem Sites.initial (h : Sites st q) : First (input st q) (action q) := by
  change stepActOf st .atom (first (shift q)).resolved Closed false = .ok (action q)
  rw [entry _ _ choice ⟨90,127⟩ rfl]
  exact h.initBlock 988

def Evidence (p : Input) := ∃ st q, p = input st q ∧ Sites st q

def grammar : Grammar := ⟨Evidence,Evidence,Stay,Test⟩

theorem sound : Sound grammar := by
  refine ⟨?_,?_,Stay.sound,Test.sound⟩
  · rintro p ⟨st,q,rfl,h⟩
    refine ⟨none,?_,h.generated⟩
    change stateOf st = .ok (.def_ 2,.atom)
    simp only [stateOf,h.state,h.layout]; rfl
  · rintro p ⟨st,q,rfl,h⟩
    exact ⟨action q,h.initial⟩

theorem Sites.covered (h : Sites st q) : Covered grammar (input st q) := by
  have e : Evidence (input st q) := ⟨st,q,rfl,h⟩
  refine ⟨e,e,⟨h.plain,⟨160,164⟩,⟨144,148⟩,⟨158,166⟩,rfl,rfl,rfl⟩,?_⟩
  intro r mem
  simp only [Input.predicates,input,safe,items,Option.map_some,Option.getD_some,
    Option.map_none,Option.getD_none,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;>
    exact ⟨h.plain,_,⟨⟨178,182⟩,⟨192,200⟩,rfl,rfl,rfl⟩,.literal true ⟨194,198⟩⟩

/-- Necessary condition screened by the hosted census before any body checks. -/
theorem shape {p} (h : Covered grammar p) :
    ∃ id owner field tid t labels, p.st.stateTy = some (.def_ id) ∧
      p.st.types[id]? = some ⟨owner,.struct [⟨field,.def_ tid⟩]⟩ ∧
      p.st.types[tid]? = some ⟨t,.atoms labels⟩ := by
  have e : Evidence p := h.layout
  obtain ⟨st,q,rfl,s⟩ := e
  exact ⟨2,"Cell","mark",0,"Color",(color q).labels,s.state,s.slot,
    (s.tables.slot (color q) (.tail _ (.head _))).labels⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.AtomChoice
