import Pipeline.Surface.Tr.Whole.Records.CacheEquality
import Std.Data.HashMap.Lemmas

/-! # Fresh resolution for the checked body frame (F0019, #440)

Rebuild declaration indexes from the source alone. Re-resolve every
materialized type alias and constant signature with its declaration's
bindings and empty memo tables. The candidate supplies no lookup to the
reference. The comparison is extensional, including misses. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.Cache
open _root_.Surface

structure Source where
  units : Array Check.SrcUnit
  model : Check.ResolvedModel
  plain : Effects.Subst

def source (s : Check.St) : Source := ⟨s.units,s.model,s.plain⟩

/-- Nominal allocations are declarations in the resolved world. Their ids
must remain stable when resolving a type again. Generic aliases, in
contrast, cache a computed result and must be expanded again. -/
private def nominal (s : Check.St) (key : String) : Bool :=
  key == "$Result" || s.genericStructs.contains key || match s.genericTypes.get? key with
    | some (⟨_,_,.variant _,_⟩,_) => true
    | _ => false

/-- Every query below starts here. Never use another query's output as
the input to a later one. There is no caller, Self or recording owner. -/
private def cold (s : Check.St) : Check.St :=
  { s with
    cur := 0, body := Check.freshBody .fn, record := false
    tySubst := [], selfTy? := none, within := none, inMono := false, synthetic := false
    aliasTys := {}, constTys := {}, boundExprs := {}, boundNames := {}
    aliasStack := [], constStack := [], monoStack := []
    monoTypes := s.monoTypes.filter fun ((k,_),_) => nominal s k }

def fresh (src : Source) : Option Check.St := do
  let (_,s) ← ((Check.run false).run {
    units := src.units, model := src.model, plain := src.plain, record := true }).toOption
  let empty := cold s
  let resolve (unit : Nat) (sub : List (String × Check.Ty)) (t : TypeExpr) :=
    ((Check.ty t).run {empty with cur := unit,tySubst := sub}).toOption.map Prod.fst
  let mut aliases := ({} : Std.HashMap String Check.Ty)
  for k in s.aliasTys.keys do
    let some (.alias target u) := s.names.get? k | none
    aliases := aliases.insert k (← resolve u [] target)
  let mut constants := ({} : Std.HashMap String Check.Ty)
  for k in s.constTys.keys do
    let some d := s.consts.get? k | none
    constants := constants.insert k (← resolve d.unit [] d.item.ty)
  let mut instances := []
  for ((k,args),t) in s.monoTypes do
    -- Result is allocated directly by resultTy. Preserve the same
    -- owner and argument checks as for a user-defined variant.
    if k == "$Result" then
      guard (args.length == 2 && !s.genericTypes.contains k && !s.genericStructs.contains k)
    if nominal s k then
      let .def_ i := t | none
      guard (s.monoOrigin.get? i == some (k,args))
      instances := ((k,args),t) :: instances
    else
      let some (⟨_,params,.alias target,_⟩,u) := s.genericTypes.get? k | none
      guard (params.length == args.length)
      let sub := (params.map (·.text)).zip args
      instances := ((k,args),← resolve u sub target) :: instances
  return {s with aliasTys := aliases, constTys := constants, monoTypes := instances.reverse}

/-- The key and value types stay attached to each lookup. The enumeration
must cover every present key, including in an arbitrary candidate. -/
structure Index where
  name : String
  Key : Type
  Value : Type
  keys : Check.St → List Key
  get : Check.St → Key → Option Value
  compare : Same Value
  complete : ∀ s k v, get s k = some v → k ∈ keys s

def table {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [Same β]
    (name : String) (f : Check.St → Std.HashMap α β) : Index where
  name := name
  Key := α
  Value := β
  keys s := (f s).keys
  get s k := (f s).get? k
  compare := inferInstance
  complete := by
    intro s k v hit
    rw [Std.HashMap.get?_eq_getElem?] at hit
    rw [Std.HashMap.mem_keys, Std.HashMap.mem_iff_isSome_getElem?, hit]
    rfl

def monoTypes : Index where
  name := "monoTypes"
  Key := String × List Check.Ty
  Value := Check.Ty
  keys s := s.monoTypes.map Prod.fst
  get s k := s.monoTypes.lookup k
  compare := inferInstance
  complete := by
    intro s k v hit
    obtain ⟨a,b,h,_⟩ := List.lookup_eq_some_iff.mp hit
    simp [h]

def maps : List Index := [
  table "boundExprs" Check.St.boundExprs, table "boundNames" Check.St.boundNames,
  table "names" Check.St.names, table "aliasTys" Check.St.aliasTys,
  table "consts" Check.St.consts, table "constTys" Check.St.constTys,
  table "callables" Check.St.callables, table "specs" Check.St.specs,
  table "fnDefs" Check.St.fnDefs, table "genericTypes" Check.St.genericTypes,
  table "genericStructs" Check.St.genericStructs, table "monoOrigin" Check.St.monoOrigin,
  table "plainFields" Check.St.plainFields, table "plainReturns" Check.St.plainReturns,
  table "refs" Check.St.refs, table "stepped" Check.St.stepped, table "ctors" Check.St.ctors,
  table "atoms" Check.St.atoms, table "genericImpls" Check.St.genericImpls]

/-- The mapping from nominal ids to definitions is part of the resolved
world. Check the arrays and ordered declaration lists as whole values. -/
private def singleton {β : Type} [Same β] (name : String) (f : Check.St → β) : Index where
  name := name
  Key := Unit
  Value := β
  keys _ := [()]
  get s _ := some (f s)
  compare := inferInstance
  complete := by simp

def inventory : List Index := monoTypes :: maps ++ [
  singleton "types" (·.types.toList), singleton "typeUnits" (·.typeUnits.toList),
  singleton "stateTy" Check.St.stateTy, singleton "derived" Check.St.derived,
  singleton "constOrder" Check.St.constOrder, singleton "callableOrder" Check.St.callableOrder]

def Index.agrees (i : Index) (s t : Check.St) : Bool :=
  letI := i.compare
  (i.keys s ++ i.keys t).all fun k => (Same.eq (i.get s k) (i.get t k)).isSome

theorem Index.lookup {i : Index} {s t : Check.St} (ok : i.agrees s t = true) (k : i.Key) :
    i.get s k = i.get t k := by
  unfold Index.agrees at ok
  by_cases h : k ∈ i.keys s ++ i.keys t
  · obtain ⟨⟨eq⟩,_⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok k h)
    exact eq
  · cases a : i.get s k with
    | some v => exact (h (List.mem_append_left _ (i.complete s k v a))).elim
    | none =>
      cases b : i.get t k with
      | some v => exact (h (List.mem_append_right _ (i.complete t k v b))).elim
      | none => rfl

def check (s : Check.St) : Bool :=
  (fresh (source s)).any fun ref => inventory.all (·.agrees s ref)

def Agrees (s t : Check.St) : Prop :=
  ∀ i ∈ inventory, ∀ k : i.Key, i.get s k = i.get t k

theorem coherence {s : Check.St} (ok : check s = true) :
    ∃ ref, fresh (source s) = some ref ∧ Agrees s ref := by
  unfold check at ok
  cases h : fresh (source s) with
  | none => simp [h] at ok
  | some ref =>
    simp only [h,Option.any_some] at ok
    exact ⟨ref,rfl,fun i mem => Index.lookup (List.all_eq_true.mp ok i mem)⟩

/-- For fixed source input no insertion order, including a different
bucket order, can affect a selected lookup. Candidate lists themselves
remain ordered. -/
theorem independent {s t : Check.St} (hs : check s = true) (ht : check t = true)
    (same : source s = source t) : Agrees s t := by
  obtain ⟨a,ha,ea⟩ := coherence hs
  obtain ⟨b,hb,eb⟩ := coherence ht
  rw [same,hb] at ha
  cases ha
  exact fun i mem k => (ea i mem k).trans (eb i mem k).symm

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.Cache
