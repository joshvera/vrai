import Pipeline.Surface.Tr.Whole.Records.AtomFrame
import Pipeline.Surface.Tr.Whole.Records.BoundRead

/-! Experimental F0019 / #248. A constant is identified by its root declaration
and its position in the selected model, including the complete source value.
The request projection is used only for lookup, never to replace checker state. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface
open Preservation.Extension (Readings)

namespace Constants

structure Binding where
  pos : Nat
  name : Ident
  value : SExpr
  span : Span
  item : ConstItem
  ty : Check.Ty

def Binding.key (b : Binding) := b.name.text
def Binding.entry (b : Binding) : Nat × Atoms.Entry :=
  (b.pos,.const b.name b.value b.span)
def Binding.definition (b : Binding) : Check.ConstDef := ⟨b.item,0,some b.value,0,true⟩

def bindings (es : List Atoms.Entry) :=
  es.zipIdx.filterMap fun
    | (e@(.const ..),i) => some (i,e)
    | _ => none

def requests (es : List Atoms.Entry) :=
  es.filter fun | .atoms .. | .const .. => false | _ => true

def declarations (f : SourceFile) :=
  (Check.constItems f.ast).filter (·.value.isNone)

structure Slot (st : Check.St) (b : Binding) : Prop where
  name : b.item.name.text = b.key
  unbound : b.item.value = none
  source : st.consts.get? b.key = some b.definition
  declared : st.constTys.get? b.key = some b.ty

end Constants

/-- Position-tagged projections of the same full list fix both the interleaving
and the binding order. The ordinary expression walk excludes
the separate trBound route, so rule out constant dependencies there. -/
structure FromConstants (ds : List Atoms.Binding) (cs : List Constants.Binding)
    (g : Graph) (m : String) (p : Input) : Prop where
  unit : p.unit = 0
  root : p.st.units[0]!.pre = ""
  listed : m ∈ g.models
  source : ∃ f mo, g.files.head? = some f ∧ f.path = g.entry ∧
    modelsNamed f m = [mo] ∧ mo.name.text = m ∧ mo.base = none ∧
    Identity p.st f mo ∧ p.st.model.entries = mo.entries ∧
    (Atoms.declarations f).Perm (ds.map (·.ty.text)) ∧
    (Constants.declarations f).Perm (cs.map (·.item))
  distinct : (ds.map (·.ty.text)).Nodup
  ids : (ds.map (·.id)).Nodup
  atoms : Atoms.bindings p.st.model.entries = ds.map (·.entry)
  tables : Atoms.Tables p.st ds
  present : cs ≠ []
  unique : (cs.map (·.key)).Nodup
  inventory : Constants.bindings p.st.model.entries = cs.map (·.entry)
  slots : ∀ b ∈ cs, Constants.Slot p.st b
  rest : Constants.requests p.st.model.entries = p.entries
  bounds : ¬ Constants.BoundRead p.st

namespace Constants

/-- Reconstruct from the two position-tagged inventories and the ordered
settings. Binding steps consume a tag at precisely the current index. -/
inductive Interleaves : Nat → List (Nat × Atoms.Entry) → List (Nat × Atoms.Entry) →
    List Atoms.Entry → List Atoms.Entry → Prop where
  | nil : Interleaves i [] [] [] []
  | atom (rest : Interleaves (i+1) ds cs rs es) :
      Interleaves i ((i,.atoms n xs sp)::ds) cs rs (.atoms n xs sp::es)
  | constant (rest : Interleaves (i+1) ds cs rs es) :
      Interleaves i ds ((i,.const n v sp)::cs) rs (.const n v sp::es)
  | other (rest : Interleaves (i+1) ds cs rs es) : Interleaves i ds cs (r::rs) (r::es)

theorem interleave {ds cs g m p} (h : FromConstants ds cs g m p) :
    Interleaves 0 (ds.map (·.entry)) (cs.map (·.entry)) p.entries p.st.model.entries := by
  rw [← h.atoms,← h.inventory,← h.rest]
  unfold Atoms.bindings bindings requests
  generalize p.st.model.entries = es
  generalize (0 : Nat) = i
  induction es generalizing i with
  | nil => exact .nil
  | cons e es ih =>
    cases e <;> simp only [List.zipIdx_cons,List.filterMap_cons,List.filter_cons,
      Bool.false_eq_true,↓reduceIte] <;> first
      | exact .atom (ih _)
      | exact .constant (ih _)
      | exact .other (ih _)

private theorem Interleaves.unchanged {i ds cs rs es} (h : Interleaves i ds cs rs es)
    {α} (f : Atoms.Entry → Option α)
    (atom : ∀ n xs sp, f (.atoms n xs sp) = none)
    (constant : ∀ n v sp, f (.const n v sp) = none) :
    es.filterMap f = rs.filterMap f := by
  induction h with
  | nil => rfl
  | atom _ ih | constant _ ih | other _ ih =>
    simp only [List.filterMap_cons,atom,constant,ih]

theorem lookup {i ds cs rs es} (h : Interleaves i ds cs rs es) (k : String) :
    settingIn es k = settingIn rs k := by
  unfold settingIn
  induction h with
  | nil => rfl
  | atom _ ih | constant _ ih | other _ ih =>
    simp only [List.reverse_cons,List.findSome?_append,ih] <;> simp

variable {ds : List Atoms.Binding} {cs : List Binding} {g : Graph} {m : String} {p : Input}

theorem expansion (h : FromConstants ds cs g m p) :
    entriesIn p.st = .ok (p.st.model.entries,0) := by
  apply Atoms.expanded
  rw [(interleave h).unchanged Atoms.spec (by intros; rfl) (by intros; rfl)]
  unfold Input.entries Input.actions Input.requests
  cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl

theorem readings (h : FromConstants ds cs g m p) : Readings p.st (settingIn p.entries) p.unit := by
  refine ⟨⟨_,by rw [h.unit]; exact expansion h,lookup (interleave h)⟩,?_⟩
  intro _
  have mem : p.init.entry "init" ∈ requests p.st.model.entries := by rw [h.rest]; exact .head _
  unfold stateless
  apply (show ∀ x : Bool, x = true → (!x) = false from fun x hx => by rw [hx]; rfl)
  exact List.any_eq_true.mpr ⟨_,(List.mem_filter.mp mem).1,rfl⟩

theorem ignored (h : FromConstants ds cs g m p) : ignoredOf p.st true [] = [] := by
  rw [ignoredOf,entriesOf,expansion h]
  simp only [Except.toOption,Option.map_some,Option.getD_some]
  rw [(interleave h).unchanged _ (by intros; rfl) (by intros; rfl)]
  unfold Input.entries Input.requests Input.actions
  cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl

theorem rejectsBound {key e u excl owner name depth}
    (hit : p.st.boundExprs.get? key = some (e,u,excl))
    (done : none ∉ Bounds.scan p.st depth ⟨owner,u,e,[]⟩)
    (found : some name ∈ Bounds.scan p.st depth ⟨owner,u,e,[]⟩) :
    ¬ FromConstants ds cs g m p :=
  fun h => h.bounds ⟨key,e,u,excl,owner,name,hit,(Bounds.scan_iff done).mp found⟩

/-- The retained unit and recording owner control the literal's type. Preserve the exclusive
upper-bound flag until tyDom applies the endpoint adjustment. -/
theorem literalBound {cx : Cx} {Φ Γ key n sp u excl} (k : Nat)
    (plain : NamedLt.Plain cx.st)
    (hit : cx.st.boundExprs.get? key = some (.mk (.int n) sp,u,excl))
    (ty : ({cx with key := cx.st.boundOwner key} : Cx).tyAtRec u sp = some .int) :
    trBound (k+3) Φ Γ cx key = .ok (Tm.intLit n,excl) := by
  rw [trBound]
  have mark : ({cx with unit := u, key := cx.st.boundOwner key, locals := [], self := none} : Cx).tyAtRec u sp =
      some .int := ty
  simp only [hit,trAt,tr,plain.want (c :=
    {cx with unit := u, key := cx.st.boundOwner key, locals := [], self := none}),bvAt,mark]
  rfl

end Constants
end Pipeline.Surface.Tr.Fragment.Whole.Records
