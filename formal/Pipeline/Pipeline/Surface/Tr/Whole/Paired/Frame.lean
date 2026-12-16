import Pipeline.Surface.Tr.Whole.Paired.Tables
import Pipeline.Surface.Tr.Whole.Selection
import Pipeline.Surface.Tr.Whole.Records.Requests

/-! One named selection and one import. Both specs contain just the two
actions. The deadlock override and optional invariant belong to the root
model, never to the imported spec. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Paired
open _root_.Surface TypedTLA
open Witness (ident path ty)

open Whole2 (Ref)

structure Pair where
  first : Ref
  later : Ref

def Pair.settings (p : Pair) :=
  [("init",Records.expr p.first),("next",Records.expr p.later)]

def Pair.entries (p : Pair) := [p.first.entry "init",p.later.entry "next"]

def actionRef (name key : String) (pos : Nat) (f : SFn) (unit : Nat) : Ref :=
  ⟨ident "State" (pos+7),ident name (pos+14),⟨pos+7,pos+18⟩,⟨pos+7,pos+18⟩,
    ⟨pos,pos+4⟩,⟨pos,pos+19⟩,f,unit,key⟩

structure Source where
  rows : Rows
  name : String
  useSite : Nat
  root : Pair
  imported : Pair
  specPath : _root_.Surface.Path
  via : Ref
  refSpan : Span
  requestSpan : Span
  inv : Option Ref
  flag : Option Whole2.Flag

def Source.refinement (p : Source) : _root_.Surface.Refinement := ⟨p.specPath,p.via.path,p.refSpan⟩
def Source.test (p : Source) := (p.inv.map Records.expr).toList
def Source.requests (p : Source) : List _root_.Surface.ModelEntry :=
  let invs : List _root_.Surface.ModelEntry := match p.inv with
    | none => []
    | some r => [.set ⟨"invariants",r.keySpan⟩
      (.mk (.seq [Records.expr r]) ⟨r.valueSpan.lo-1,r.valueSpan.hi+1⟩) r.settingSpan]
  invs ++ [.refines [p.refinement] p.requestSpan] ++ Whole2.flags p.flag

def Source.q (p : Source) := path "main" (p.useSite+7)
def Source.entries (p : Source) :=
  _root_.Surface.ModelEntry.spec p.q ⟨p.useSite,p.useSite+12⟩ :: p.requests
def Source.expanded (p : Source) := p.root.entries ++ p.requests
def Source.recorded (p : Source) : Check.RefineRec :=
  ⟨p.imported.settings,1,.def_ 3,p.imported.first.key,p.imported.later.key,p.via.key⟩

def Declared (g : Graph) (st : Check.St) (rows : Rows) : Prop :=
  ∀ k f u, (k,f,u) ∈ rows.functions → ∃ file o, g.files[u]? = some file ∧
    (o,f) ∈ file.ast.items.flatMap headers ∧
    k = st.units[u]!.pre ++ headerKey (o,f)

structure Valid (p : Source) (g : Graph) (st : Check.St) : Prop where
  checked : Check.checkModel g p.name true = .ok st
  tables : Lookup p.rows st
  declared : Declared g st p.rows
  source : ∃ f mo sp, Selection g p.name f mo sp ∧ Identity st f mo ∧
    mo.name.text = p.name ∧ mo.base = none ∧ mo.entries = p.entries ∧
    sp.name.text = "main" ∧ sp.entries = p.root.entries ∧
    (Check.findSpec p.q).run { st with cur := 0 } = .ok ((sp,0),{ st with cur := 0 })
  dependency : ∃ file sp, g.files[1]? = some file ∧ st.units[1]?.map (·.path) = some file.path ∧
    specsNamed file "main" = [sp] ∧ sp.entries = p.imported.entries ∧
    (Check.findSpec p.specPath).run { st with cur := 0 } = .ok ((sp,1),{ st with cur := 0 })
  entries : st.model.entries = p.entries
  refined : st.refined = #[p.recorded]
  first : p.root.first.Installed g st 0
  later : p.root.later.Installed g st 0
  specFirst : p.imported.first.Installed g st 1
  specLater : p.imported.later.Installed g st 1
  via : st.callables.get? p.via.key = some (.fn [.def_ 1] (.def_ 3))
  receiver : p.via.decl.selfParam.isSome = true ∧ p.via.decl.params = []
  mapping : st.fnDefs.get? p.via.key = some (p.via.decl,0)
  tests : ∀ r ∈ p.inv.toList, Records.Installed g st r

variable {p : Source} {g : Graph} {st : Check.St}

theorem Valid.expansion (h : Valid p g st) :
    entriesIn st = .ok (p.expanded,0) ∧ stateless st = false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,actions,lookup⟩ := h.source
  rw [entriesIn,stateless,h.entries,Source.entries]
  dsimp only
  rw [List.forIn_cons]
  dsimp only
  rw [lookup]
  simp only [Except.mapError,Bind.bind,Except.bind,pure,Except.pure,actions]
  unfold Source.expanded Pair.entries Source.requests
  cases p.inv <;> cases p.flag <;> exact ⟨rfl,rfl⟩

theorem Valid.behavior (v : Valid p g st) :
    behaviorOf st = .ok ⟨0,p.root.first.owner.text,p.root.first.resolved,p.root.later.resolved⟩ := by
  have i : settingIn p.expanded "init" = some (Records.expr p.root.first) := by
    unfold Source.expanded Pair.entries Source.requests
    cases p.inv <;> cases p.flag <;> rfl
  have n : settingIn p.expanded "next" = some (Records.expr p.root.later) := by
    unfold Source.expanded Pair.entries Source.requests
    cases p.inv <;> cases p.flag <;> rfl
  simp only [behaviorOf,v.expansion.1,Bind.bind,Except.bind,i,n,Records.expr,refPath,
    pure,Except.pure,Ref.path,v.first.site,v.first.table,v.later.site,v.later.table,v.tables.fx]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Paired
