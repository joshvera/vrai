import Pipeline.Surface.Tr.Whole.Records.CheckerTables
import Pipeline.Surface.Tr.Whole.Records.CheckerTypeTrail
import Pipeline.Surface.Tr.Whole.Records.CheckerRegistry

/-! Nominal IDs in checker values refer to rows already allocated.
Include expression types observed by the scanner as well as types
returned to the checker itself. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)

/-- A checker value may refer to allocated rows and to endpoints.
The latter are indexed by the earlier recordings still preserved here. -/
structure Extent where
  rows : Nat
  retains : St → Prop
  slots : Option String → Pass.NameSite → Prop
  types : Cells
  resolutions : St → Prop

/-- Index the earlier states whose uncontested resolutions are still
preserved. Only the two resolution tables and their clash set matter. -/
def resHistory (s : St) := fun prior => Pass.ResFrame prior s

def extent (s : St) : Extent :=
  ⟨s.types.size, fun t => Pass.BoundFrame t s, occupied s, cells s, resHistory s⟩

instance : LE Extent := ⟨fun a b => a.rows ≤ b.rows ∧ (∀ t, a.retains t → b.retains t) ∧
  (∀ o p, a.slots o p → b.slots o p) ∧ PreservesTypes a.types b.types ∧
  (∀ s, a.resolutions s → b.resolutions s)⟩

theorem Extent.refl (n : Extent) : n ≤ n :=
  ⟨Nat.le_refl _,fun _ => id,fun _ _ => id,.refl _,fun _ => id⟩

theorem Extent.trans {n m k : Extent} (a : n ≤ m) (b : m ≤ k) : n ≤ k :=
  ⟨Nat.le_trans a.1 b.1,fun t h => b.2.1 t (a.2.1 t h),
   fun o p h => b.2.2.1 o p (a.2.2.1 o p h),a.2.2.2.1.trans b.2.2.2.1,
   fun s h => b.2.2.2.2 s (a.2.2.2.2 s h)⟩

theorem Extent.trail {s t : St} (le : extent s ≤ extent t) : TypeTrail s t :=
  ⟨le.2.2.1,le.2.2.2.1,le.2.2.2.2 s (Pass.ResFrame.refl s)⟩

theorem Extent.write {s t : St} (rows : t.types = s.types)
    (keys : t.boundExprs = s.boundExprs) (names : t.boundNames = s.boundNames)
    (trail : TypeTrail s t) : extent s ≤ extent t :=
  ⟨by simp [extent,rows],fun _ h => Pass.BoundFrame.trans h (.same keys names),
    trail.occupied,trail.types,fun _ h => Pass.ResFrame.trans h trail.resolutions⟩

def Extent.push (n : Extent) : Extent := { n with rows := n.rows + 1 }

theorem Extent.grow (n : Extent) : n ≤ n.push :=
  ⟨Nat.le_succ _,fun _ => id,fun _ _ => id,.refl _,fun _ => id⟩

/-- A range must come from a successful type check whose endpoint
recordings are still available. No syntax restriction on either bound. -/
def Origin (n : Extent) (l h : String) : Prop :=
  ∃ d lo hi inclusive sp s t,
    (Check.tyAt d (.mk (.range lo hi inclusive) sp)).run s = .ok (.range l h,t) ∧ n.retains t

variable {α β κ : Type} {n m : Extent}

class Bound (α : Type) where
  holds : Extent → α → Prop
  more : ∀ {n m a}, n ≤ m → holds n a → holds m a

abbrev Good {α : Type} [Bound α] (n : Extent) (a : α) := Bound.holds n a

instance (priority := low) trivialBound : Bound α := ⟨fun _ _ => True, fun _ _ => trivial⟩

instance [Bound α] [Bound β] : Bound (α × β) :=
  ⟨fun n p => Good n p.1 ∧ Good n p.2, fun h p => ⟨Bound.more h p.1, Bound.more h p.2⟩⟩
instance [Bound α] : Bound (List α) :=
  ⟨fun n xs => ∀ a ∈ xs, Good n a, fun h p _ i => Bound.more h (p _ i)⟩
instance [Bound α] : Bound (Array α) :=
  ⟨fun n xs => Good n xs.toList, fun h p => Bound.more h p⟩
instance [Bound α] : Bound (Option α) :=
  ⟨fun n x => ∀ a, x = some a → Good n a, fun h p _ i => Bound.more h (p _ i)⟩
instance [Bound α] : Bound (ForInStep α) :=
  ⟨fun n x => match x with | .yield a | .done a => Good n a, by
    intro n m a h p; cases a <;> exact Bound.more h p⟩
instance [BEq κ] [Hashable κ] [Bound α] : Bound (Std.HashMap κ α) :=
  ⟨fun n xs => ∀ k, Good n (xs.get? k), fun h p k => Bound.more h (p k)⟩

inductive Nominal (n : Extent) : Check.Ty → Prop where
  | single {i} (lt : i < n.rows) : Nominal n (.def_ i)
  | list {ts} (xs : ∀ t ∈ ts, Nominal n t) : Nominal n (.tuple ts)
  | option {t} (x : Nominal n t) : Nominal n (.option t)
  | set {t} (x : Nominal n t) : Nominal n (.set t)
  | seq {t} (x : Nominal n t) : Nominal n (.seq t)
  | map {k v} (x : Nominal n k) (y : Nominal n v) : Nominal n (.map k v)
  | range {l h} (source : Origin n l h) : Nominal n (.range l h)
  | scalar {t} (h : match t with
      | .def_ _ | .tuple _ | .option _ | .set _ | .seq _ | .map .. | .range .. => False
      | _ => True) : Nominal n t

instance : Bound Check.Ty := ⟨Nominal,by
  intro n m t h p
  induction p with
  | single lt => exact .single (Nat.lt_of_lt_of_le lt h.1)
  | list _ ih => exact .list ih
  | map _ _ x y => exact .map x y
  | range src =>
    obtain ⟨d,lo,hi,inc,sp,s,t,run,keep⟩ := src
    exact .range ⟨d,lo,hi,inc,sp,s,t,run,h.2.1 t keep⟩
  | scalar a => exact .scalar a
  | set _ a => exact .set a
  | option _ a => exact .option a
  | seq _ a => exact .seq a⟩

instance : Bound Check.V := ⟨fun n v => Good n v.ty, fun h p => Bound.more h p⟩
instance : Bound Check.Field := ⟨fun n f => Good n f.ty, fun h p => Bound.more h p⟩
instance : Bound Check.Ctor := ⟨fun n c => Good n c.fields, fun h p => Bound.more h p⟩
instance : Bound Check.DefKind := ⟨fun n k => match k with
  | .struct fs => Good n fs
  | .variant cs => Good n cs
  | _ => True, by intro n m a h p; cases a <;> first | trivial | exact Bound.more h p⟩
instance : Bound Check.TypeDef := ⟨fun n d => Good n d.kind, fun h p => Bound.more h p⟩
instance : Bound Check.TypeName := ⟨fun n x => match x with
  | .def_ i => i < n.rows
  | _ => True, by intro n m a h p; cases a <;> first | trivial | exact Nat.lt_of_lt_of_le p h.1⟩
instance : Bound Check.Body :=
  ⟨fun n b => Good n (b.scopes,b.selfTy,b.owner), fun h p => Bound.more h p⟩
/-- Pending methods are registered with a qualified key. The empty
key is reserved for lookup after an ordinary endpoint check. -/
instance : Bound Check.Pending :=
  ⟨fun n p => Good n (p.owner,p.subst) ∧ p.key ≠ "",
    fun h p => ⟨Bound.more h p.1,p.2⟩⟩
instance : Bound Check.Callable := ⟨fun n c => match c with
  | .fn ps r | .action ps r => Good n (ps,r)
  | _ => True, by intro n m a h p; cases a <;> first | trivial | exact Bound.more h p⟩
instance : Bound Check.ActionCall :=
  ⟨fun n p => Good n (p.params,p.state), fun h p => Bound.more h p⟩

def Ids (n : Extent) (xs : Std.HashMap String (List (Nat × Nat))) :=
  ∀ k v, xs.get? k = some v → ∀ pair ∈ v, pair.1 < n.rows

/-- Every allocated declaration has a unit at the same index. Filling a
forward declaration changes its kind but keeps both tables the same size. -/
def Homes (rows : Array Check.TypeDef) (units : Array Nat) := rows.size = units.size

theorem Homes.modify {rows : Array Check.TypeDef} {units : Array Nat} {i f}
    (h : Homes rows units) : Homes (rows.modify i f) units := by
  simpa only [Homes,Array.size_modify] using h

theorem Homes.push {rows : Array Check.TypeDef} {units : Array Nat} {d u}
    (h : Homes rows units) : Homes (rows.push d) (units.push u) := by
  simpa only [Homes,Array.size_push,Nat.add_right_cancel_iff] using h

/-- Every specialized write has an installed owner, even when its
text is the empty string. Ordinary checks do not require an owner. -/
def Owned (s : St) : Prop := (s.inMono || s.synthetic) = true → s.within.isSome = true

theorem Owned.marked {s : St} (eq : s.within.isSome = true) : Owned s := fun _ => eq

theorem Owned.quiet {s : St} (mono : s.inMono = false) (syn : s.synthetic = false) :
    Owned s := by simp [Owned,mono,syn]

/-- Ordinary header keys are determined at the end of the type pass.
Pin that environment to the recording input. The condition on the log
then travels backwards even across the initial name-table writes. -/
def beforeHeaders : M Unit := do
  Check.declareTypes
  Check.declareConsts false
  Check.checkGivens
  Check.defineTypes

def HeaderEnv (s : St) : Prop :=
  ∃ a, beforeHeaders.run (BodyEntry.recordingStart s) = .ok ((),a) ∧ Pass.Env a s

def HeaderLog (s : St) : Prop :=
  ∃ a, beforeHeaders.run (BodyEntry.recordingStart s) = .ok ((),a) ∧
    Pass.Unique {a with callableOrder := s.callableOrder}

/-- A getter installed before a bound visit must still have its
signature. Selection supplies the registration log at the final exit. -/
def GetterIndex (s : St) : Prop := HeaderLog s → Pass.Getters s

-- Separate the ordinary index fields from the evidence for earlier
-- writes. This lets a first write retain the index at its own entry.
structure Indexed (n : Extent) (s : St) (history : Prop) : Prop where
  types : Good n s.types
  names : Good n s.names
  ctors : Ids n s.ctors
  atoms : Ids n s.atoms
  aliases : Good n s.aliasTys
  consts : Good n s.constTys
  callables : Good n s.callables
  derived : Good n s.derived
  body : Good n s.body
  self : Good n s.selfTy?
  subst : Good n s.tySubst
  monoTypes : Good n s.monoTypes
  origin : Good n s.monoOrigin
  pending : Good n s.pending
  homes : Homes s.types s.typeUnits
  entries : history
  tyAt : Good n s.tyAt
  monoTy : Good n s.monoTy
  patTy : Good n s.patTy
  monoPat : Good n s.monoPat
  owned : Owned s
  getters : GetterIndex s

abbrev ConstantTable := Std.HashMap String Check.ConstDef

/-- Computed bounds can precede the end of declaration collection.
A path needs presence of its constant, even if later declarations
have extended the table. -/
def KeepsConstants (xs ys : ConstantTable) : Prop :=
  ∀ k, xs.contains k = true → ys.contains k = true

theorem KeepsConstants.refl {xs : ConstantTable} : KeepsConstants xs xs := fun _ => id

theorem KeepsConstants.insert {xs : ConstantTable} {k row} :
    KeepsConstants xs (xs.insert k row) := by
  intro name hit
  simp [Std.HashMap.contains_insert,hit]

theorem sameInput {s t : St} (h : Stable s t) :
    BodyEntry.recordingStart t = BodyEntry.recordingStart s :=
  congrArg (fun src : BodyLimits.Cache.Source =>
    ({units := src.units, model := src.model, plain := src.plain, record := true} : St)) h

theorem HeaderEnv.later {s t : St} (env : HeaderEnv s) (later : Pass.Env s t) : HeaderEnv t := by
  obtain ⟨a,run,base⟩ := env
  exact ⟨a,by rwa [sameInput later.input],base.trans later⟩

theorem HeaderEnv.earlier {s t : St} (env : HeaderEnv t) (pre : Pass.Env s t) : HeaderEnv s :=
  env.later ⟨Eq.symm pre.input,pre.names.symm,pre.generic.symm⟩

theorem HeaderEnv.log {s : St} (env : HeaderEnv s) (h : Pass.Unique s) : HeaderLog s := by
  obtain ⟨a,run,base⟩ := env
  have trail : Pass.Trail {a with callableOrder := s.callableOrder} s :=
    ⟨⟨base.input,base.names,base.generic⟩,List.suffix_refl _⟩
  exact ⟨a,run,trail.unique h⟩

theorem HeaderEnv.unique {s : St} (env : HeaderEnv s) (h : HeaderLog s) : Pass.Unique s := by
  obtain ⟨a,run,base⟩ := env
  obtain ⟨b,other,nd⟩ := h
  rw [run] at other
  cases other
  have trail : Pass.Trail s {a with callableOrder := s.callableOrder} :=
    ⟨⟨Eq.symm base.input,base.names.symm,base.generic.symm⟩,List.suffix_refl _⟩
  exact trail.unique nd

theorem HeaderLog.earlier {s t : St} (log : HeaderLog t) (input : Stable s t)
    (order : s.callableOrder <:+ t.callableOrder) : HeaderLog s := by
  obtain ⟨a,run,h⟩ := log
  have trail : Pass.Trail {a with callableOrder := s.callableOrder}
      {a with callableOrder := t.callableOrder} := ⟨⟨rfl,rfl,rfl⟩,order⟩
  exact ⟨a,by rwa [← sameInput input],trail.unique h⟩

/-- Keep the exact expression exit. A later ordinary signature may
need separation from specializations before its reads can be used. -/
def CallTrail (s t : St) : Prop :=
  s.callableOrder <:+ t.callableOrder ∧
    (HeaderLog t → ∀ {k row}, s.callables.get? k = some row → t.callables.get? k = some row)

theorem CallTrail.frame {s t : St} (x : CallTrail s t) (h : HeaderLog t) : Pass.CallFrame s t :=
  ⟨x.1,fun _ => x.2 h⟩

theorem CallTrail.ofFrame {s t : St} (h : Pass.CallFrame s t) : CallTrail s t :=
  ⟨h.order,fun ⟨_,_,ok⟩ => h.read ok.order⟩

theorem CallTrail.same {s t : St} (order : t.callableOrder = s.callableOrder)
    (calls : t.callables = s.callables) : CallTrail s t :=
  .ofFrame (.same order calls)

theorem CallTrail.trans {s t u : St} (x : CallTrail s t) (y : CallTrail t u)
    (input : Stable t u) : CallTrail s u :=
  ⟨x.1.trans y.1,fun h _ _ hit => y.2 h (x.2 (h.earlier input y.1) hit)⟩

theorem GetterIndex.keep {s t : St} (known : GetterIndex s) (source : Stable s t)
    (rows : t.derived = s.derived) (step : CallTrail s t) : GetterIndex t :=
  fun h => Pass.Getters.transfer (known (h.earlier source step.1)) rows (step.2 h)

theorem GetterIndex.append {s : St} {owner name key ty ps}
    (known : GetterIndex s) (sig : s.callables.get? key = some (.fn ps ty)) :
    GetterIndex {s with derived := s.derived ++ [(owner,name,key,ty)]} := by
  intro h o n k t mem
  rcases List.mem_append.mp mem with old | added
  · exact known h old
  cases List.mem_singleton.mp added
  exact ⟨ps,sig⟩

/-- Once a constructor or field can be read, its row is no longer a
reservation. Empty rows can still change during declaration checking. -/
structure PopulatedRows (units : Array Check.SrcUnit) (a b : Array Check.TypeDef) : Prop where
  fixed : Pass.OrderedTypes units → ∀ {id : Nat} {name kind},
    a[id]? = some ⟨name,kind⟩ → Pass.Unfilled kind = false →
    b[id]? = some ⟨name,kind⟩
  record : Pass.OrderedTypes units → ∀ {id : Nat} {name fs},
    a[id]? = some ⟨name,.struct fs⟩ → ∃ gs, b[id]? = some ⟨name,.struct gs⟩

namespace PopulatedRows
variable {units : Array Check.SrcUnit} {a b c : Array Check.TypeDef}

theorem refl : PopulatedRows units a a :=
  ⟨fun _ _ _ _ hit _ => hit,fun _ _ _ _ hit => ⟨_,hit⟩⟩

theorem trans (first : PopulatedRows units a b) (last : PopulatedRows units b c) :
    PopulatedRows units a c := by
  refine ⟨fun ok _ _ _ hit full => last.fixed ok (first.fixed ok hit full) full,?_⟩
  intro ok i k fs hit
  obtain ⟨_,slot⟩ := first.record ok hit
  exact last.record ok slot

theorem push {row} : PopulatedRows units a (a.push row) := by
  have old {i : Nat} {d} (hit : a[i]? = some d) : (a.push row)[i]? = some d := by
    have lt := (Array.getElem?_eq_some_iff.mp hit).choose
    rw [Array.getElem?_push_lt lt,← Array.getElem?_eq_getElem lt]
    exact hit
  exact ⟨fun _ _ _ _ hit _ => old hit,fun _ _ _ _ hit => ⟨_,old hit⟩⟩

/-- Only a struct definition can fill an empty struct reservation. -/
def Matching (units : Array Check.SrcUnit) (a : Array Check.TypeDef) (id : Nat)
    (kind : Check.DefKind) : Prop :=
  Pass.OrderedTypes units → ∀ {key fs}, a[id]? = some ⟨key,.struct fs⟩ →
    ∃ gs, kind = .struct gs

theorem fill {id name kind} (blank : Pass.OrderedTypes units → Pass.Reserved a id name)
    (same : Matching units a id kind) :
    PopulatedRows units a (a.modify id fun d => {d with kind := kind}) := by
  constructor
  · intro ok j k initial hit full
    have ne : id ≠ j := by
      rintro rfl
      obtain ⟨_,slot,empty⟩ := blank ok
      rw [hit] at slot
      cases slot
      exact Bool.noConfusion (full.symm.trans empty)
    rw [Array.getElem?_modify,ite_eq_right ne]
    exact hit
  intro ok j k fs hit
  rw [Array.getElem?_modify]
  split
  · rename_i eq
    cases eq
    obtain ⟨gs,rfl⟩ := same ok hit
    exact ⟨gs,by rw [hit]; rfl⟩
  exact ⟨fs,hit⟩

theorem later {s t} (step : Pass.Tables s t) : PopulatedRows t.units s.types t.types :=
  ⟨fun _ _ _ _ hit _ => step.slot hit,fun _ _ _ _ hit => ⟨_,step.slot hit⟩⟩
end PopulatedRows

/-- Membership suffices to exclude a missing binder slot. A later
ordinary visit can overwrite its type, and a specialized visit may
shadow it. Neither can turn a successful lookup into a missing one. -/
def PatternSlots (s t : St) : Prop :=
  (∀ p, s.patTy.get? p ≠ none → t.patTy.get? p ≠ none) ∧
  (∀ p, s.monoPat.get? p ≠ none → t.monoPat.get? p ≠ none)

theorem PatternSlots.refl (s : St) : PatternSlots s s := ⟨keepSame,keepSame⟩

theorem PatternSlots.trans {s t u : St} (left : PatternSlots s t) (right : PatternSlots t u) :
    PatternSlots s u :=
  ⟨fun p h => right.1 p (left.1 p h),fun p h => right.2 p (left.2 p h)⟩

/-- Registration may continue after the bound has been evaluated.
The global constructor list grows independently of the callable log. -/
def ExitTrail (s t : St) := CallTrail s t ∧ Pass.Published s.ctors t.ctors ∧
  PopulatedRows t.units s.types t.types ∧ PatternSlots s t

def callHistory (s : St) := fun prior => ExitTrail prior s

/-- Retain the actual entry snapshot, including the histories of
endpoints already present there. Track the immutable source, checker
modes, occupied addresses, type agreement, resolutions and callable
reads through later writes. Another use of this key may have different locals, receiver,
unit and substitution. -/
inductive WriteAt : BodyLimits.Cache.Source → (Bool × Bool × Bool) →
    (Option String → Pass.NameSite → Prop) → Cells → (St → Prop) → ConstantTable → (St → Prop) →
    String → Check.BoundPayload → Option Check.BoundInfo → Prop where
  | first {source flags later types resolutions constants calls k b info d e dec s v post name out}
      (input : source = BodyLimits.Cache.source s) (modes : flags = Pass.modeBits s)
      (run : (Check.boundConstAt (d+1) e dec).run s = .ok (k,out))
      (checked : (Check.withBody (Check.freshBody (.const false))
        (Check.exprAt d e (some .int))).run s = .ok (v,post))
      (fresh : post.boundExprs.get? k = none)
      (payload : Check.boundPayload e post.cur dec = b)
      (write : Check.recordBound post b name = .ok (k,out))
      (context : info = some (post.boundInfo name))
      (valid : Indexed (extent s) s True)
      (prior : ∀ j x, s.boundExprs.get? j = some x →
        WriteAt (BodyLimits.Cache.source s) (Pass.modeBits s) (occupied s) (cells s)
          (resHistory s) s.consts (callHistory s) j x (s.boundNames.get? j))
      (saved : KeepsSlots post later) (agree : PreservesTypes (cells post) types)
      (names : resolutions post) (present : KeepsConstants s.consts constants) (protectedCalls : calls post) :
      WriteAt source flags later types resolutions constants calls k b info

def FirstWrite (st : St) :=
  WriteAt (BodyLimits.Cache.source st) (Pass.modeBits st) (occupied st) (cells st)
    (resHistory st) st.consts (callHistory st)

def Entries (s : St) : Prop :=
  ∀ k b, s.boundExprs.get? k = some b → FirstWrite s k b (s.boundNames.get? k)

theorem Entries.keep {s t : St} (h : Entries s)
    (source : BodyLimits.Cache.source t = BodyLimits.Cache.source s)
    (flags : Pass.modeBits t = Pass.modeBits s)
    (keys : t.boundExprs = s.boundExprs) (names : t.boundNames = s.boundNames)
    (trail : TypeTrail s t) (keep : KeepsConstants s.consts t.consts) (step : CallTrail s t)
    (published : Pass.Published s.ctors t.ctors) (rows : PopulatedRows t.units s.types t.types)
    (patterns : PatternSlots s t) : Entries t := by
  intro k x hit
  rw [keys] at hit
  unfold FirstWrite
  rw [source,flags,names]
  obtain ⟨input,modes,run,checked,fresh,payload,write,context,valid,prior,saved,agree,rest,present,calls⟩ := h _ _ hit
  exact .first input modes run checked fresh payload write context valid prior
    (fun o p a => trail.occupied o p (saved o p a)) (agree.trans trail.types)
    (Pass.ResFrame.trans rest trail.resolutions) (fun k found => keep k (present k found))
    ⟨CallTrail.trans calls.1 step source,calls.2.1.trans published,by
      have units : t.units = s.units := congrArg BodyLimits.Cache.Source.units source
      rw [units] at rows ⊢
      exact calls.2.2.1.trans rows, calls.2.2.2.trans patterns⟩

theorem Entries.rows {s : St} {a : Array Check.TypeDef} (known : Entries s)
    (later : PopulatedRows s.units s.types a) : Entries {s with types := a} :=
  known.keep rfl rfl rfl rfl ⟨.refl s,.refl _,.same rfl rfl rfl⟩ .refl (.same rfl rfl) .refl later (.refl _)

abbrev State (n : Extent) (s : St) := Indexed n s (Entries s)

theorem Indexed.withEntries {n s P Q} (ok : Indexed n s P) (next : Q) : Indexed n s Q := by
  cases ok
  constructor <;> assumption

instance : Bound St := ⟨State, by
  intro n m a h p
  cases p
  constructor <;> first | assumption | apply Bound.more h; assumption | (intro k v i pair j; apply Nat.lt_of_lt_of_le _ h.1; solve_by_elim)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
