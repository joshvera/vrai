import Pipeline.Surface.Tr.Whole.Records.CheckerBook
import Pipeline.Surface.Tr.Whole.Records.CheckerResolution
import Pipeline.Surface.Tr.Whole.Records.BodySupport

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

/-- Syntax reached from a declaration table is checked at its own
home, even when first requested by a different instance. -/
instance : Support FieldDecl := ⟨fun k f => Good k f.ty⟩
instance : Support Payload := ⟨fun k p => match p with
  | .positional ts => Good k ts
  | .named fs => Good k fs
  | .none => True⟩
instance : Support CtorDecl := ⟨fun k c => Good k c.payload⟩
instance : Support TypeDef := ⟨fun k t => match t with
  | .alias ty => Good k ty
  | .variant cs => Good k cs
  | .atoms => True⟩
instance : Support TypeItem := ⟨fun k t => Good k t.def_⟩
/-- Formula bodies are followed by the model pass for type slots.
The name proof ends at declarations, before formula expansion. -/
def FormulaSupport {ρ : SlotRole} (k : FocusFor ρ) (b : _root_.Surface.Block) : Prop :=
  if ρ = .expression then Good k b else True

instance : Support FnItem := ⟨fun k f => Good k f.params ∧ Good k f.ret ∧
  (Pass.formulaClass f ≠ none → FormulaSupport k f.body)⟩
instance : Support StructItem := ⟨fun k t => Good k t.fields ∧ Good k t.derived⟩
instance : Support ImplItem := ⟨fun k i => Good k i.tyArgs ∧ Good k i.items⟩
/-- A constant RHS is visited by the scheduled value pass only. Its
support is checked at that visit, independently of the reusable type
declarations. Retaining the RHS here would require a saved assignment
slot to be disjoint from its own source forever. -/
instance : Support ModelEntry := ⟨fun k e => match e with
  | .set _ v _ => Good k v
  | _ => True⟩
instance : Support SpecItem := ⟨fun k t => Good k t.entries⟩
instance : Support Check.ResolvedModel := ⟨fun k m => Good (k.home 0) m.entries⟩
instance : Support Check.Callable := ⟨fun k c => match c with
  | .formula f _ u => FormulaSupport (k.home u) f.body
  | _ => True⟩
instance : Support Check.TypeName := ⟨fun k t => match t with
  | .alias term u => Good (k.home u) term
  | _ => True⟩
instance : Support Check.ConstDef := ⟨fun k c => Good (k.home c.unit) c.item.ty⟩
instance : Support (StructItem × Nat) := ⟨fun k i => Good (k.home i.2) i.1⟩
instance : Support (TypeItem × Nat) := ⟨fun k i => Good (k.home i.2) i.1⟩
instance : Support (Nat × ImplItem) := ⟨fun k i => Good (k.home i.1) i.2⟩
instance : Support (SpecItem × Nat) := ⟨fun k i => Good (k.home i.2) i.1⟩

instance : Support ConstItem := ⟨fun k c => Good k c.ty⟩
instance : Support Given := ⟨fun k g => match g with
  | .type _ t _ => Good k t
  | .const .. => True⟩
instance : Support UseItem := ⟨fun k u => Good k u.givens⟩
instance : Support (UseItem × Nat) := ⟨fun k p => Good (k.home p.2) p.1⟩
instance : Support ModelItem := ⟨fun k m => Good k m.entries⟩
instance : Support Item := ⟨fun k i => match i with
  | .use u => Good k u
  | .const c => Good k c
  | .type t => Good k t
  | .struct s => Good k s
  | .impl i => Good k i
  | .fn f => Good k f
  | .spec s => Good k s
  | .model m => Good k m
  | _ => True⟩
instance : Support File := ⟨fun k f => Good k f.items⟩
instance : Support Check.SrcUnit := ⟨fun k u =>
  Good (k.home k.mode.cur) u.file ∧ Good k u.used⟩

variable {ρ : SlotRole}

def Files (k : FocusFor ρ) (units : Array Check.SrcUnit) : Prop :=
  ∀ u : Nat, Good (k.home u) units[u]!

structure Tables (k : FocusFor ρ) (s : St) : Prop where
  names : Good k s.names
  consts : Good k s.consts
  structs : Good k s.genericStructs
  types : Good k s.genericTypes
  impls : Good k s.genericImpls
  builtin : Good k s.builtinImpls
  model : Good k s.model
  specs : Good k s.specs
  calls : Good k s.callables
  files : Files k s.units

def Address.stored (a : Address) (s : St) : Prop :=
  match a.owner with
  | none => s.tyAt.get? (a.unit,a.span.lo,a.span.hi) = a.expected
  | some owner =>
    let key := (owner,a.unit,a.span.lo,a.span.hi)
    s.monoTy.get? key = a.expected ∧ s.monoClash.contains key = false

/-- When protecting an ordinary caller, the *entire* specialized
namespace for its key must stay empty. Path and type spans can differ. -/
def Outside (reserved : Reservation) (m : Mode) :=
  ∀ key, reserved.map Prod.fst = some key → m.owner ≠ some key

def Watch.empty (s : St) (key : String) : Watch → Prop
  | .name site => s.monoRes.get? (key,site) = none
  | .pattern site => s.monoPat.get? (key,site) = none

def Vacant (reserved : Reservation) (s : St) :=
  ∀ key, reserved.map Prod.fst = some key → ∀ p,
    (∀ site, reserved.bind Prod.snd = some site → site = p) → Watch.empty s key p

variable {o : Reservation} {m : Mode} {s t : St}

theorem Outside.plain (mode : m.owner = none) : Outside o m := by
  intro key _ hit
  rw [mode] at hit
  contradiction

theorem Outside.free : Outside none m := by intro key eq; contradiction

theorem Vacant.owner {key} (h : Vacant (some (key,none)) s) :
    ∀ p, s.monoRes.get? (key,p) = none :=
  fun p => h key rfl (.name p) (by intro _ bad; contradiction)

theorem Vacant.patterns {key} (h : Vacant (some (key,none)) s) :
    ∀ p, s.monoPat.get? (key,p) = none :=
  fun p => h key rfl (.pattern p) (by intro _ bad; contradiction)

def reservedTables (s : St) := (s.monoRes,s.monoPat)

theorem Vacant.same (h : Vacant o s) (eq : reservedTables t = reservedTables s) : Vacant o t := by
  obtain ⟨res,pat⟩ := Prod.mk.inj eq
  intro key eq p selected
  have empty := h key eq p selected
  cases p <;> simp only [Watch.empty,res,pat] <;> exact empty

/-- A new specialized entry identifies the exact checker write.
Ordinary recording, a missing owner and existing entries are excluded. -/
theorem noteSite {sp r key site}
    (run : (Check.noteRes sp r).run s = .ok ((),t))
    (empty : s.monoRes.get? (key,site) = none)
    (present : t.monoRes.get? (key,site) ≠ none) :
    (Mode.ofState s).owner = some key ∧ site = (s.cur,sp.lo,sp.hi) ∧
      t.monoRes.get? (key,site) = some r := by
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; contradiction
  split at run
  · rename_i active
    split at run
    · rename_i name owner
      cases run
      by_cases eq : (name,s.cur,sp.lo,sp.hi) = (key,site)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        refine ⟨by simp [Mode.owner,Mode.ofState,active,owner],rfl,?_⟩
        have fresh : (name,s.cur,sp.lo,sp.hi) ∉ s.monoRes := by simpa using empty
        simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,
          fresh,not_false_eq_true,beq_self_eq_true,true_and,↓reduceIte]
      exfalso
      apply present
      simpa [Std.HashMap.getElem?_insertIfNew,eq] using empty
    cases run; contradiction
  cases run; exact (present empty).elim

theorem Vacant.note {sp r} (h : Vacant o s) (ok : Outside o m)
    (mode : Mode.ofState s = m) (run : (Check.noteRes sp r).run s = .ok ((),t)) :
    Vacant o t := by
  intro key eq p selected
  have empty := h key eq p selected
  cases p
  · apply Classical.byContradiction
    intro present
    exact ok key eq (mode ▸ (noteSite run empty present).1)
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  repeat' first | split at run | solve | cases run; exact empty

theorem Vacant.pattern {sp ty} (h : Vacant o s) (ok : Outside o m)
    (mode : Mode.ofState s = m) (run : (Check.notePat sp ty).run s = .ok ((),t)) :
    Vacant o t := by
  simp only [Check.notePat,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact h
  split at run
  · rename_i active
    split at run
    · rename_i name within
      cases run
      intro key eq p selected
      have empty := h key eq p selected
      cases p
      · exact empty
      have diff : name ≠ key := by
        rintro rfl
        apply ok name eq
        simp [← mode, Mode.owner, Mode.ofState,active,within]
      simpa [Watch.empty,Std.HashMap.getElem?_insertIfNew,diff] using empty
    cases run; exact h
  cases run; exact h

/-- Expression types retain their saved values. Names and specialized
patterns must remain absent at the protected occurrence. -/
def Protected (ρ : SlotRole) (a : Address) (s : St) : Prop :=
  match ρ with
  | .expression => a.stored s
  | .resolution => Pass.resolution s a.owner (a.unit,a.span.lo,a.span.hi) = none
  | .pattern => ∀ key, a.owner = some key → s.monoPat.get? (key,a.unit,a.span.lo,a.span.hi) = none

structure State (k : FocusFor ρ) (s : St) : Prop extends Tables k s where
  mode : Mode.ofState s = k.mode
  protectedSite : Protected ρ k.key s
  outside : Outside k.key.reserved k.mode
  vacant : Vacant k.key.reserved s

instance : Support St := ⟨State⟩

variable {k : FocusFor ρ} {s t : St} {m : Mode}

theorem State.stored {k : Focus} (h : State k s) : k.key.stored s := h.protectedSite

theorem Tables.change (h : Tables k s) : Tables (⟨k.key,m⟩ : FocusFor ρ) s :=
  ⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,h.specs,h.calls,h.files⟩

theorem State.restore (h : State k s) (eq : Mode.ofState t = m) (names : t.names = s.names)
    (consts : t.consts = s.consts) (structs : t.genericStructs = s.genericStructs)
    (types : t.genericTypes = s.genericTypes) (impls : t.genericImpls = s.genericImpls)
    (builtin : t.builtinImpls = s.builtinImpls) (model : t.model = s.model)
    (specs : t.specs = s.specs) (calls : t.callables = s.callables)
    (ordinary : t.tyAt = s.tyAt) (mono : t.monoTy = s.monoTy)
    (clash : t.monoClash = s.monoClash) (units : t.units = s.units)
    (res : reservedTables t = reservedTables s) (ordinaryRes : t.resAt = s.resAt) (allowed : Outside k.key.reserved m) :
    State (⟨k.key,m⟩ : FocusFor ρ) t := by
  have ht := h.toTables.change (m := m)
  refine ⟨?_,eq,?_,allowed,h.vacant.same res⟩
  · constructor <;> first
      | rw [names]; exact ht.names
      | rw [consts]; exact ht.consts
      | rw [structs]; exact ht.structs
      | rw [types]; exact ht.types
      | rw [impls]; exact ht.impls
      | rw [builtin]; exact ht.builtin
      | rw [model]; exact ht.model
      | rw [specs]; exact ht.specs
      | rw [calls]; exact ht.calls
      | rw [units]; exact ht.files
  · cases ρ
    · unfold Protected Address.stored; rw [ordinary,mono,clash]; exact h.protectedSite
    · unfold Protected Pass.resolution; rw [(Prod.mk.inj res).1,ordinaryRes]; exact h.protectedSite
    · unfold Protected; rw [(Prod.mk.inj res).2]; exact h.protectedSite

theorem State.plain (h : State k s) (names : t.names = s.names) (consts : t.consts = s.consts)
    (structs : t.genericStructs = s.genericStructs) (types : t.genericTypes = s.genericTypes)
    (impls : t.genericImpls = s.genericImpls) (builtin : t.builtinImpls = s.builtinImpls)
    (model : t.model = s.model) (specs : t.specs = s.specs) (calls : t.callables = s.callables)
    (mode : Mode.ofState t = Mode.ofState s) (ordinary : t.tyAt = s.tyAt)
    (mono : t.monoTy = s.monoTy) (clash : t.monoClash = s.monoClash) (units : t.units = s.units)
    (res : reservedTables t = reservedTables s) (ordinaryRes : t.resAt = s.resAt) :
    State k t :=
  h.restore (mode.trans h.mode) names consts structs types impls builtin model specs calls
    ordinary mono clash units res ordinaryRes h.outside

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
