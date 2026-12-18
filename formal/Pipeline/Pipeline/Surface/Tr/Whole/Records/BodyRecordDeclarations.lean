import Pipeline.Surface.Tr.Whole.Records.CheckerRegistry
import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks

/-! F0019, #440. The ordinary declaration pass and generic
instantiation check each field name before resolving its type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St M Field)
open BodyHistory (bindRun)
open BodyHistory.Pass (Tables step)

variable {b z : St} {d : Nat} {decls : List FieldDecl} {fs : List Field}

private def declareOne (d : Nat) (f : FieldDecl) (acc : List Field) :
    M (ForInStep (List Field)) := do
  if acc.any (·.name == f.name.text) then
    Check.err f.name.span s!"field {f.name.text} is declared twice"
  return .yield (acc ++ [⟨f.name.text, ← Check.tyAt d f.ty⟩])

private theorem declarationLoop {acc : List Field}
    (run : (forIn decls acc (declareOne d)).run b = .ok (fs,z))
    (unique : (acc.map (·.name)).Nodup) :
    (fs.map (·.name)).Nodup ∧
      fs.map (·.name) = acc.map (·.name) ++ decls.map (·.name.text) ∧ Tables b z := by
  induction decls generalizing b acc with
  | nil => cases run; exact ⟨unique,by simp,.refl _⟩
  | cons f decls ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,_,first,rest⟩ := bindRun run
    unfold declareOne at first
    split at first
    · contradiction
    rename_i fresh
    obtain ⟨t,_,typed,added⟩ := bindRun first
    cases added
    have absent : f.name.text ∉ acc.map (·.name) := by
      intro mem
      obtain ⟨g,hit,eq⟩ := List.mem_map.mp mem
      exact fresh (List.any_eq_true.mpr ⟨g,hit,by simp [eq]⟩)
    obtain ⟨ok,eq,later⟩ := ih rest (by simpa [List.nodup_append,unique] using absent)
    exact ⟨ok,by simp [eq],(((step d).tyAt _).tables typed).trans later⟩

/-- The loop used by generic structs and named variant payloads. -/
def declaredAt (d : Nat) (decls : List FieldDecl) : M (List Field) :=
  forIn decls [] (declareOne d) >>= fun fs => pure fs

private theorem declaredRows (run : (declaredAt d decls).run b = .ok (fs,z)) :
    (fs.map (·.name)).Nodup ∧ fs.map (·.name) = decls.map (·.name.text) ∧ Tables b z := by
  unfold declaredAt at run
  obtain ⟨_,_,loop,last⟩ := bindRun run
  cases last
  exact declarationLoop loop (by simp)

theorem declaredNames (run : (declaredAt d decls).run b = .ok (fs,z)) :
    (fs.map (·.name)).Nodup ∧ fs.map (·.name) = decls.map (·.name.text) :=
  ⟨(declaredRows run).1,(declaredRows run).2.1⟩

/-- Generic declarations may allocate additional definitions while
checking field types. All earlier rows, including the reservation
for the generic struct itself, survive the substitution scope. -/
theorem genericFieldNames {unit sub}
    (run : (Check.inDeclaration unit sub (declaredAt d decls)).run b = .ok (fs,z)) :
    (fs.map (·.name)).Nodup ∧ fs.map (·.name) = decls.map (·.name.text) ∧
      ∀ i, i < b.types.size → z.types[i]? = b.types[i]? := by
  obtain ⟨_,_,u,v,checked,_,_,before,after⟩ := declarationRun run
  obtain ⟨unique,order,tables⟩ := declaredRows checked
  refine ⟨unique,order,?_⟩
  rw [← before,← after]
  exact tables.rows

theorem fieldNames (run : (Check.fields decls).run b = .ok (fs,z)) :
    (fs.map (·.name)).Nodup ∧ fs.map (·.name) = decls.map (·.name.text) := by
  unfold Check.fields at run
  exact declaredNames (d := checkDepth) (b := b) (z := z) run

/-- Payload declarations share the same checks at ordinary and
specialized depths. Positional fields use decimal indices as keys. -/
def payloadFields (d : Nat) : Payload → M (List Field)
  | .none => pure []
  | .named fields => declaredAt d fields
  | .positional ts => (ts.zip (List.range ts.length)).mapM fun (te,j) => do
      return (⟨toString j, ← Check.tyAt d te⟩ : Field)

private theorem positionalKeys {xs : List (TypeExpr × Nat)}
    (run : (xs.mapM fun (pair : TypeExpr × Nat) => do
      return (⟨toString pair.2, ← Check.tyAt d pair.1⟩ : Field)).run b = .ok (fs,z)) :
    fs.map (·.name) = (xs.map Prod.snd).map toString := by
  induction xs generalizing b fs with
  | nil => cases run; rfl
  | cons entry xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨_,_,one,rest⟩ := bindRun run
    obtain ⟨_,_,_,out⟩ := bindRun one
    cases out
    obtain ⟨_,_,more,last⟩ := bindRun rest
    cases last
    simp only [List.map_cons,ih more]

theorem payloadNames {p : Payload}
    (run : (payloadFields d p).run b = .ok (fs,z)) :
    (fs.map (·.name)).Nodup := by
  cases p with
  | none => cases run; exact .nil
  | named => exact (declaredNames run).1
  | positional ts =>
    rw [positionalKeys (xs := ts.zip (List.range ts.length)) (d := d) run,
      List.map_snd_zip (by simp)]
    refine List.pairwise_map.mpr (List.Pairwise.imp ?_ List.nodup_range)
    intro i j ne eq
    apply ne
    have h := congrArg String.toList eq
    simp only [Nat.toString_eq_repr,Nat.toList_repr] at h
    simpa using congrArg (fun xs => Nat.ofDigitChars 10 xs 0) h

/-- The property concerns names within a payload. Different constructors
may use the same field names. -/
def DistinctPayloads (cs : List Check.Ctor) : Prop :=
  ∀ c ∈ cs, (c.fields.map (·.name)).Nodup

private theorem extendPayload {cs : List Check.Ctor} {p : Payload} {name : String}
    (prior : DistinctPayloads cs) (run : (payloadFields d p).run b = .ok (fs,z)) :
    DistinctPayloads (cs ++ [⟨name,fs⟩]) := by
  intro c mem
  rcases List.mem_append.mp mem with old | added
  · exact prior c old
  obtain rfl := List.mem_singleton.mp added
  exact payloadNames run

def specializedCtors (d : Nat) (owner : Ident) (ds : List CtorDecl) : M (List Check.Ctor) := do
  let mut cs : List Check.Ctor := []
  for item in ds do
    if cs.any (·.name == item.name.text) then
      Check.err item.name.span s!"{owner.text} has two constructors {item.name.text}"
    let fs ← match item.payload with
      | .none => pure []
      | .named fs => declaredAt d fs
      | .positional ts => (ts.zip (List.range ts.length)).mapM fun (te,j) => do
          return (⟨toString j, ← Check.tyAt d te⟩ : Field)
    cs := cs ++ [⟨item.name.text,fs⟩]
  return cs

private theorem ctorLoop {α : Type} {xs : List α} {cs acc : List Check.Ctor}
    {f : α → List Check.Ctor → M (ForInStep (List Check.Ctor))}
    (stepNames : ∀ x prev b z result, DistinctPayloads prev →
      (f x prev).run b = .ok (result,z) → (match result with | .yield cs | .done cs => DistinctPayloads cs))
    (prior : DistinctPayloads acc) (run : (forIn xs acc f).run b = .ok (cs,z)) :
    DistinctPayloads cs := by
  induction xs generalizing b acc with
  | nil => cases run; exact prior
  | cons item xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨result,u,one,rest⟩ := bindRun run
    have next := stepNames item acc b u result prior one
    cases result with
    | yield => exact ih next rest
    | done => cases rest; exact next

theorem specializedNames {owner ds cs}
    (run : (specializedCtors d owner ds).run b = .ok (cs,z)) :
    DistinctPayloads cs := by
  unfold specializedCtors at run
  obtain ⟨_,_,loop,last⟩ := bindRun run
  cases last
  refine ctorLoop ?_ (by simp [DistinctPayloads]) loop
  intro item prev b z result prior one
  dsimp only at one
  split at one
  · contradiction
  split at one <;> (
    obtain ⟨_,_,fields,out⟩ := bindRun one
    cases out)
  · exact extendPayload (d := d) (p := .none) prior fields
  · exact extendPayload (d := d) (p := .named _) prior fields
  · exact extendPayload (d := d) (p := .positional _) prior fields

/-- Ordinary constructors also register their owner and index. Keep
the registry update in the run even though it leaves the row unchanged. -/
def ordinaryCtor (owner : Ident) (id : Nat) (pair : CtorDecl × Nat)
    (cs : List Check.Ctor) : M (ForInStep (List Check.Ctor)) := do
  let (item,i) := pair
  if cs.any (·.name == item.name.text) then
    Check.err item.name.span s!"{owner.text} has two constructors {item.name.text}"
  let fs ← match item.payload with
    | .none => pure []
    | .named fs => declaredAt checkDepth fs
    | .positional ts => (ts.zip (List.range ts.length)).mapM fun (te,j) => do
        return (⟨toString j, ← Check.tyAt checkDepth te⟩ : Field)
  let key ← Check.q item.name.text
  modify fun st => {st with ctors := st.ctors.insert key (st.ctors.getD key [] ++ [(id,i)])}
  return .yield (cs ++ [⟨item.name.text,fs⟩])

theorem ordinaryPayloadNames {owner id cs} {xs : List (CtorDecl × Nat)}
    (run : (forIn xs [] (ordinaryCtor owner id)).run b = .ok (cs,z)) :
    DistinctPayloads cs := by
  refine ctorLoop ?_ (by simp [DistinctPayloads]) run
  rintro ⟨item,i⟩ prev b z result prior one
  unfold ordinaryCtor at one
  dsimp only at one
  split at one
  · contradiction
  split at one <;> (
    obtain ⟨_,_,fields,rest⟩ := bindRun one
    obtain ⟨_,_,_,rest⟩ := bindRun rest
    obtain ⟨_,_,_,out⟩ := bindRun rest
    cases out)
  · exact extendPayload (d := checkDepth) (p := .none) prior fields
  · exact extendPayload (d := checkDepth) (p := .named _) prior fields
  · exact extendPayload (d := checkDepth) (p := .positional _) prior fields

private theorem shownList {ts : List Check.Ty} {out : List String}
    (each : ∀ t ∈ ts, ∀ {s u v}, (Check.showTy t).run s = .ok (v,u) → u = s)
    (run : (ts.mapM Check.showTy).run b = .ok (out,z)) : z = b := by
  induction ts generalizing b out with
  | nil => cases run; rfl
  | cons t ts ih =>
    rw [List.mapM_cons] at run
    obtain ⟨_,_,first,rest⟩ := bindRun run
    obtain ⟨_,_,more,last⟩ := bindRun rest
    cases last
    exact (ih (fun x h => each x (List.mem_cons_of_mem _ h)) more).trans (each t (.head _) first)

private theorem showRead {t : Check.Ty} {v : String}
    (run : (Check.showTy t).run b = .ok (v,z)) : z = b := by
  induction t using Check.showTy.induct generalizing b v z <;> rw [Check.showTy] at run
  all_goals try cases run; rfl
  all_goals
    obtain ⟨_,m,first,rest⟩ := bindRun run
    first
    | obtain ⟨_,_,second,last⟩ := bindRun rest
      cases last
      exact Eq.trans (b := m) (by solve_by_elim) (by solve_by_elim)
    | cases rest
      first
      | apply_assumption; exact first
      | exact shownList (by assumption) first

/-- A cache miss reserves the next row before checking any fields.
Even recursive specializations publish the unique field list back
into that row, independently of later allocations. -/
theorem freshStructNames {key : String} {tys : List Check.Ty} {sp : Span}
    {item unit ty}
    (miss : b.monoTypes.lookup (key,tys) = none)
    (found : b.genericStructs.get? key = some (item,unit))
    (run : (Check.instTysAt (d+1) key tys sp).run b = .ok (ty,z)) :
    ty = .def_ b.types.size ∧
      ∃ name fs, z.types[b.types.size]? = some ⟨name,.struct fs⟩ ∧
        (fs.map (·.name)).Nodup ∧ fs.map (·.name) = item.fields.map (·.name.text) := by
  rw [Check.instTysAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,before,rest⟩ := bindRun run
  cases before
  simp only [miss] at rest
  obtain ⟨shown,_,printed,rest⟩ := bindRun rest
  cases shownList (fun _ _ => showRead) printed
  obtain ⟨_,_,get,rest⟩ := bindRun rest
  cases get
  simp only [found] at rest
  obtain ⟨_,_,reserve,rest⟩ := bindRun rest
  obtain ⟨fs,m,checked,last⟩ := bindRun rest
  cases reserve
  cases last
  obtain ⟨unique,order,rows⟩ := genericFieldNames (d := d) (decls := item.fields) checked
  let name := if tys.isEmpty then key else s!"{key}<{", ".intercalate shown}>"
  have slot : m.types[b.types.size]? = some ⟨name,.struct []⟩ := by
    rw [rows _ (by simp)]
    exact Array.getElem?_push_size
  refine ⟨rfl,name,fs,?_,unique,order⟩
  change (m.types.modify b.types.size fun t => {t with kind := .struct fs})[b.types.size]? = _
  rw [Array.getElem?_modify,ite_eq_left rfl,slot]
  rfl

/-- The run that determined a particular struct row. The table
extension may include further instantiations or a cache hit. -/
inductive FieldOrigin (z : St) (id : Nat) : Prop where
  | ordinary {b m a decls fields row}
      (slot : b.types[id]? = some row)
      (checked : (Check.fields decls).run b = .ok (fields,m))
      (posted : (Check.setKind id (.struct fields)).run m = .ok ((),a))
      (later : Tables a z) : FieldOrigin z id
  | generic {b a d key tys sp item unit}
      (miss : b.monoTypes.lookup (key,tys) = none)
      (found : b.genericStructs.get? key = some (item,unit))
      (checked : (Check.instTysAt (d+1) key tys sp).run b = .ok (.def_ id,a))
      (later : Tables a z) : FieldOrigin z id

variable {id : Nat}

theorem FieldOrigin.names (origin : FieldOrigin z id)
    (decl : z.types[id]!.kind = .struct fs) : (fs.map (·.name)).Nodup := by
  suffices ∃ name fields, z.types[id]? = some ⟨name,.struct fields⟩ ∧
      (fields.map (·.name)).Nodup by
    obtain ⟨name,fields,slot,unique⟩ := this
    rw [getElem!_def,slot] at decl
    cases decl
    exact unique
  cases origin with
  | @ordinary b m a ds fields row slot checked posted later =>
    obtain ⟨unique,_,tables⟩ := declaredRows (d := checkDepth) (decls := ds) (b := b)
      (z := m) (fs := fields) checked
    refine ⟨row.name,fields,later.slot ?_,unique⟩
    cases posted
    change (m.types.modify id fun t => {t with kind := .struct fields})[id]? = _
    rw [Array.getElem?_modify,ite_eq_left rfl,tables.slot slot]
    rfl
  | generic miss found checked later =>
    obtain ⟨eq,name,fields,slot,unique,_⟩ := freshStructNames miss found checked
    cases eq
    exact ⟨name,fields,later.slot slot,unique⟩

theorem FieldOrigin.later {a : St} (origin : FieldOrigin b id) (tables : Tables b a) :
    FieldOrigin a id := by
  cases origin with
  | ordinary slot checked posted later => exact .ordinary slot checked posted (later.trans tables)
  | generic miss found checked later => exact .generic miss found checked (later.trans tables)

/-- A cache hit returns its saved index without touching the table.
Only this branch needs the origin for a previously allocated row. -/
theorem instStructOrigin {key : String} {tys : List Check.Ty} {sp : Span} {item unit}
    (found : b.genericStructs.get? key = some (item,unit))
    (run : (Check.instTysAt (d+1) key tys sp).run b = .ok (.def_ id,z))
    (cached : b.monoTypes.lookup (key,tys) = some (.def_ id) → FieldOrigin b id) :
    FieldOrigin z id := by
  cases hit : b.monoTypes.lookup (key,tys) with
  | none => exact .generic hit found run (.refl _)
  | some t =>
    rw [Check.instTysAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,before,rest⟩ := bindRun run
    cases before
    simp only [hit] at rest
    cases rest
    exact cached hit

/-- Lowering the written arguments can allocate a specialization
before the outer request. Inspect the cache in the state returned by
that very traversal. -/
theorem instGenericOrigin {key : String} {args : List TypeExpr} {sp : Span} {item unit}
    (found : b.genericStructs.get? key = some (item,unit))
    (run : (Check.instGenericAt (d+2) key args sp).run b = .ok (.def_ id,z))
    (cached : ∀ {tys m}, (args.mapM (Check.tyAt (d+1))).run b = .ok (tys,m) →
      m.monoTypes.lookup (key,tys) = some (.def_ id) → FieldOrigin m id) :
    FieldOrigin z id := by
  rw [Check.instGenericAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,get,rest⟩ := bindRun run
  cases get
  simp only [found,pure_bind] at rest
  split at rest
  · contradiction
  obtain ⟨tys,m,lowered,inst⟩ := bindRun rest
  have safe : BodyHistory.Pass.Safe (args.mapM (Check.tyAt (d+1))) :=
    fun lock r => BodyHistory.Pass.listMap fun t _ => (step (d+1)).tyAt t lock r
  have same := ((safe.run (b := true) lowered).names rfl).2
  exact instStructOrigin (same.symm ▸ found) inst (cached lowered)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
