import Pipeline.Surface.Tr.Whole2.Selection
import Pipeline.Surface.Tr.Preservation.ModelAssembly

/-! F0019, #248. Keep each predicate occurrence, including its own
resolution site. Names alone cannot distinguish two imported declarations. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA
open Whole2 (Ref Flag flags)
open Preservation.Extension (Pred)

def expr (r : Ref) : SExpr := .mk (.path r.path) r.valueSpan

structure Installed (g : _root_.Surface.Graph) (st : Check.St) (r : Ref) : Prop where
  source : ∃ f, ∃ o : Ident, g.files[r.unit]? = some f ∧
    (some o,r.decl) ∈ f.ast.items.flatMap headers ∧ o.text = r.owner.text ∧
    r.decl.name.text = r.member.text
  site : st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) = some (.fn r.key)
  table : st.fnDefs.get? r.key = some (r.decl,r.unit)

structure Group where
  key : Span
  value : Span
  setting : Span
  items : List Ref

def items (x : Option Group) : List Ref := (x.map (·.items)).getD []

def group (name : String) : Option Group → Whole2.Entries
  | none => []
  | some x => [.set ⟨name,x.key⟩ (.mk (.seq (x.items.map expr)) x.value) x.setting]

structure Input where
  st : Check.St
  unit : Nat
  id : Nat
  record : StructItem
  fields : List Check.Field
  S : Ty
  init : Ref
  next : Ref
  constraints : Option Group
  invariants : Option Group
  flag : Option Flag

def Input.actions (p : Input) := [p.init.entry "init",p.next.entry "next"]
def Input.requests (p : Input) :=
  group "constraints" p.constraints ++ group "invariants" p.invariants ++ flags p.flag
def Input.entries (p : Input) := p.actions ++ p.requests
def Input.deadlock (p : Input) := (p.flag.map (·.on)).getD true
def Input.predicates (p : Input) := items p.constraints ++ items p.invariants

/-- Selection is supplied by the caller. The local grammar consumes the
expanded source entries, without selecting a file, model or spec itself. -/
abbrev Frame := _root_.Surface.Graph → String → Input → Prop

structure FrameSound (frame : Frame) : Prop where
  expand : ∀ {g m p}, frame g m p → entriesIn p.st = .ok (p.entries,p.unit)
  active : ∀ {g m p}, frame g m p → stateless p.st = false

structure Valid (frame : Frame) (g : _root_.Surface.Graph) (m : String) (p : Input) : Prop where
  frameEvidence : frame g m p
  checked : Check.checkModel g m true = .ok p.st
  entry : ∃ f, g.files.head? = some f
  plain : NamedLt.Plain p.st
  init : p.init.Installed g p.st p.unit
  next : p.next.Installed g p.st p.unit
  source : ∃ f, g.files[p.init.unit]? = some f ∧ .struct p.record ∈ f.ast.items
  owner : p.record.name.text = p.init.owner.text
  names : p.record.fields.map (·.name.text) = p.fields.map (·.name)
  state : p.st.stateTy = some (.def_ p.id)
  slot : p.st.types[p.id]? = some ⟨p.st.units[p.init.unit]!.pre ++ p.record.name.text,
    .struct p.fields⟩
  home : p.st.typeUnits[p.id]? = some p.init.unit
  installed : ∀ r ∈ p.predicates, Installed g p.st r

variable {g : _root_.Surface.Graph} {st : Check.St} {r : Ref} {S : Ty}

theorem Installed.resolve (h : Installed g st r) :
    refFn st (expr r) = .ok r.resolved := by
  simp only [refFn,expr,refPath,pure,Except.pure,Bind.bind,Except.bind,pathKey,Ref.path,
    h.site,h.table]
  rfl

/-- The alignment fixes the declaration and unit as well as the
predicate term at every index. Duplicate names are never coalesced. -/
inductive Aligned (st : Check.St) (S : Ty) : List Ref → List (Pred S) → Prop where
  | nil : Aligned st S [] []
  | cons {r : Ref} {t rs ts} (lookup : refFn st (expr r) = .ok r.resolved)
      (body : statePredFn st S (fun _ => none) r.resolved = .ok t)
      (rest : Aligned st S rs ts) : Aligned st S (r::rs) (t::ts)

def names (rs : List Ref) := rs.map (·.decl.name.text)

theorem aligned {rs : List Ref}
    (sites : ∀ r ∈ rs, Installed g st r)
    (bodies : ∀ r ∈ rs, ∃ t, statePredFn st S (fun _ => none) r.resolved = .ok t) :
    ∃ ts, Aligned st S rs ts ∧
      (rs.map expr).mapM (statePred st S) = .ok ts ∧
      (rs.map expr).mapM (refName st) = .ok (names rs) := by
  induction rs with
  | nil => exact ⟨[],.nil,rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨ts,pair,terms,labels⟩ := ih (fun x hx => sites x (.tail _ hx))
      (fun x hx => bodies x (.tail _ hx))
    obtain ⟨t,body⟩ := bodies r (.head _)
    have hit := (sites r (.head _)).resolve
    have pred : statePred st S (expr r) = .ok t := by
      rw [statePred,statePredIn,hit]; exact body
    have label : refName st (expr r) = .ok r.decl.name.text := by
      rw [refName,hit]; rfl
    refine ⟨t::ts,.cons hit body pair,?_,?_⟩
    · rw [List.map_cons,List.mapM_cons,pred,terms]; rfl
    · rw [List.map_cons,List.mapM_cons,label,labels]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records
