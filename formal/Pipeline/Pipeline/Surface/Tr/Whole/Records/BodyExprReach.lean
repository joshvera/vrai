import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks
import Pipeline.Surface.Tr.Whole.Records.BodyExprRestores
import Pipeline.Surface.Tr.Whole.Records.BodyExprIf
import Pipeline.Surface.Tr.Whole.Records.BodyExprMatch
import Pipeline.Surface.Tr.Whole.Records.BodyExprTyped
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoots
import Pipeline.Surface.Tr.Whole.Records.BodyExprElements
import Pipeline.Surface.Tr.Whole.Records.BodyExprOperands
import Pipeline.Surface.Tr.Whole.Records.BodyExprWrites
import Pipeline.Surface.Tr.Whole.Records.BodyExprActionSlots

/-! F0019, #440. Selected expression positions and their target scopes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyEntry (Entry Requested Scope)
open BodyHistory (bindRun scopeRun)

open _root_.Surface.Check in
private def initializerStep (depth id : Nat) (name : Ident) (decls : List Check.Field)
    (g : Ident × Option SExpr) (seen : List String) : Check.M (ForInStep (List String)) := do
  let expr := Check.exprAt depth
  let pathExpr := Check.pathExprAt depth
  let valueOf (name : Ident) (value : Option SExpr) (fty : Check.Ty) : M V := do
    match value with
    | some v => expr v (some fty)
    | none =>
      let pv ← pathExpr ⟨[name], name.span⟩ (some fty)
      expectTy pv.ty fty name.span
      return coerce pv fty
  let (f,v) := g
  let some d := decls.find? (·.name == f.text) | do
    if (← derivedField id f.text).isSome then
      err f.span s!"{f.text} is derived from {name.text}'s other fields, so a struct doesn't give it"
    err f.span s!"{name.text} has no field {f.text}"
    return .yield seen
  if seen.contains f.text then err f.span s!"field {f.text} is given twice"
  let _ ← valueOf f v d.ty
  return .yield (f.text :: seen)

/-- Successful explicit checks in source order. Rejection of duplicates
happens before each check. The rows below retain only successful visits. -/
inductive Initializers (i : Nat) (fs : List Check.Field) :
    St → List (Ident × Option SExpr) → St → Prop where
  | nil {b} : Initializers i fs b [] b
  | cons {x e tail b f v a z}
      (found : fs.find? (·.name == x.text) = some f)
      (checked : (Check.exprAt i e (some f.ty)).run b = .ok (v,a))
      (rest : Initializers i fs a tail z) :
      Initializers i fs b ((x,some e)::tail) z

theorem Initializers.cut {i fs b xs x e ys z}
    (steps : Initializers i fs b (xs ++ (x,some e)::ys) z) :
    ∃ a f v u, Initializers i fs b xs a ∧ fs.find? (·.name == x.text) = some f ∧
      (Check.exprAt i e (some f.ty)).run a = .ok (v,u) ∧ Initializers i fs u ys z := by
  induction xs generalizing b with
  | nil =>
    cases steps with
    | cons found checked tail => exact ⟨_,_,_,_,.nil,found,checked,tail⟩
  | cons g gs ih =>
    cases steps with
    | cons found checked tail =>
      obtain ⟨a,f,v,u,left,hit,run,right⟩ := ih tail
      exact ⟨a,f,v,u,.cons found checked left,hit,run,right⟩

/-- Move a frame at the spread boundary backwards through the
remaining initializers. Recording and cache effects stay in the states. -/
theorem Initializers.before {i fs b gs z m}
    (steps : Initializers i fs b gs z) (keep : Preserves m z) : Preserves m b := by
  induction steps with
  | nil => exact keep
  | cons _ checked _ ih =>
    have keep := ih keep
    obtain ⟨body,unit,owner,record,mode⟩ := exprPreserves checked
    exact ⟨body.symm.trans keep.1, unit.symm.trans keep.2.1, owner.symm.trans keep.2.2.1,
      record.symm.trans keep.2.2.2.1,mode.symm.trans keep.2.2.2.2⟩

private theorem initializerLoop {i fs b gs z given out id name}
    (full : ∀ x, (x,none) ∉ gs)
    (loop : (forIn gs given (initializerStep i id name fs)).run b = .ok (out,z)) :
    Initializers i fs b gs z ∧ out = (gs.map (·.1.text)).reverse ++ given := by
  induction gs generalizing given b with
  | nil => rw [List.forIn_nil] at loop; cases loop; exact ⟨.nil,rfl⟩
  | cons g gs ih =>
    obtain ⟨x,_ | e⟩ := g
    · exact False.elim (full x List.mem_cons_self)
    rw [List.forIn_cons] at loop
    obtain ⟨flag,a,head,tail⟩ := bindRun loop
    unfold initializerStep at head
    dsimp only at head
    split at head
    · rename_i f found
      split at head
      · contradiction
      obtain ⟨v,u,checked,ret⟩ := bindRun head
      cases ret
      obtain ⟨steps,seen⟩ := ih (fun y mem => full y (List.mem_cons_of_mem _ mem)) tail
      exact ⟨.cons found checked steps,by simpa using seen⟩
    · obtain ⟨_,_,_,bad⟩ := bindRun head
      split at bad <;> contradiction

def Covered (fs : List Check.Field) (gs : List (Ident × Option SExpr)) : Prop :=
  ∀ f ∈ fs, ∃ x e, gs.find? (·.1.text == f.name) = some (x,some e)

private theorem covered {fs : List Check.Field} {gs : List (Ident × Option SExpr)} {out}
    (full : ∀ x, (x,none) ∉ gs)
    (seen : out = (gs.map (·.1.text)).reverse ++ [])
    (all : fs.find? (!out.contains ·.name) = none) : Covered fs gs := by
  intro f mem
  have hit := List.find?_eq_none.mp all f mem
  have present : f.name ∈ gs.map (·.1.text) := by simpa [seen,List.contains_iff_mem] using hit
  obtain ⟨g,here,same⟩ := List.mem_map.mp present
  have found : (gs.find? (·.1.text == f.name)).isSome := List.find?_isSome.mpr ⟨g,here,by simp [same]⟩
  obtain ⟨⟨x,_ | e⟩,read⟩ := Option.isSome_iff_exists.mp found
  · exact False.elim (full x (List.mem_of_find?_eq_some read))
  exact ⟨x,e,read⟩

/- Replay the checker through struct initializers. A constructor
fallback stops just before resolution, even after a generic lookup. -/
open _root_.Surface.Check in
def recordStart (depth : Nat) (p : Path) (targs : List TypeExpr)
    (fields : List (Ident × Option SExpr)) (want : Option Check.Ty) (span : Span) : Check.M (Option (List Check.Field × St)) := do
  let selfName : Option Ident := match p.segments with
    | [n] => if n.text == "Self" then some n else none
    | _ => none
  let this : Option (Nat × Ident) ← match selfName with
    | some n => do
      let some (.def_ id) := (← get).body.owner
        | err p.span "`Self` is the type of an `impl`, and this isn't in one"
      pure (some (id, n))
    | none => pure none
  let named : Option (Nat × Ident) ← match this with
    | some f => pure (some f)
    | none => do
      match ← scopedPath p with
      | (u, [n]) =>
        let key := (← get).units[u]!.pre ++ n.text
        if (← get).genericStructs.contains key then
          if !targs.isEmpty then
            match ← instGenericAt depth key targs p.span with
            | .def_ id => pure (some (id, n))
            | _ => pure none
          else
            let origin : Option Nat ← match want with
              | some (.def_ id) => pure (if ((← get).monoOrigin.get? id).map (·.1) == some key then some id else none)
              | _ => pure none
            match origin with
            | some id => pure (some (id, n))
            | none => err p.span s!"{pathText p} needs type arguments here: write `{pathText p}::<..> \{ .. }`"
        else
          unless targs.isEmpty do err span "type arguments on a struct literal are outside the Lean surface checker"
          match (← get).names.get? key with
          | some (.def_ id) => pure (some (id, n))
          | _ => pure none
      | _ => pure none
  if let some (id, name) := named then
    if let .struct decls := (← defOf id).kind then
      let before ← get
      let _ ← forIn fields ([] : List String) (initializerStep depth id name decls)
      return some (decls,before)
  return none

open BodyHistory.Index (State Good extent Extent) in
/-- Generic arguments can allocate the row before the first explicit
field. The spread sees the later extent, after all overrides, including
shorthand reads. Keep the two states at their own extents. -/
theorem recordIndices {i p args gs w s b fs first a}
    (run : (recordStart i p args gs w s).run b = .ok (some (fs,first),a))
    (valid : State (extent b) b) :
    State (extent first) first ∧ Good (extent first) fs ∧
      extent first ≤ extent a ∧ State (extent a) a := by
  have _ih := BodyHistory.Index.step i
  unfold recordStart at run
  extract_lets selfName stop named cont at run
  let keeps (u : St) (m : Check.M (Option (List Check.Field × St))) :=
    State (extent u) u → m.run u = .ok (some (fs,first),a) →
      State (extent first) first ∧ Good (extent first) fs ∧
        extent first ≤ extent a ∧ State (extent a) a
  have got : ∀ arg u, keeps u (named arg) := by
    intro arg u state step
    unfold named stop at step
    split at step
    · rename_i id name
      obtain ⟨_,_,read,rest⟩ := bindRun step
      cases read
      split at rest
      · rename_i fields eq
        obtain ⟨_,_,get,loop⟩ := bindRun rest
        cases get
        obtain ⟨_,_,check,ret⟩ := bindRun loop
        cases ret
        have kind := Good.kind (Good.arrayBang (i := id) state.types (Good.row Good.atoms))
        rw [eq] at kind
        have rows := Good.records kind
        have safe : BodyHistory.Index.Safe (extent first)
            (forIn gs ([] : List String) (initializerStep i id name fs)) := by
          unfold initializerStep
          checker_index
        obtain ⟨le,after,_⟩ := safe (Extent.refl _) state check
        exact ⟨state,rows,le,after⟩
      · cases rest
    · cases step
  have bind : ∀ {α} [BodyHistory.Index.Bound α] {m : Check.M α} {u}
      {f : α → Check.M (Option (List Check.Field × St))},
      BodyHistory.Index.Safe (extent u) m → (∀ t z, keeps z (f t)) → keeps u (m >>= f) := by
    intro α _ m u f safe next held step
    obtain ⟨t,z,pre,tail⟩ := bindRun step
    exact next t z (safe (Extent.refl _) held pre).2.1 tail
  have more : ∀ arg u, keeps u (cont arg) := by
    intro arg u
    unfold cont
    repeat' first
      | exact got _ _
      | (apply bind; · checker_index
         intro t m)
      | (split <;> (try simp only))
  suffices ∀ m, keeps b m → m.run b = .ok (some (fs,first),a) →
      State (extent first) first ∧ Good (extent first) fs ∧
        extent first ≤ extent a ∧ State (extent a) a by
    refine this _ ?_ run
    cases selfName with
    | none => exact bind (by checker_index) more
    | some n =>
      apply bind
      · checker_index
      intro t m
      cases t.body.owner with
      | none => exact bind (by checker_index) more
      | some ty => cases ty <;> exact bind (by checker_index) more
  exact fun _ safe => safe valid

private def BeforeFields (first a : St) (fs : List Check.Field) (b : St)
    (m : Check.M (Option (List Check.Field × St))) : Prop :=
  m.run b = .ok (some (fs,first),a) → BodyHistory.Pass.Progress true b first

private theorem BeforeFields.bind {α} {b first a fs} {m : Check.M α}
    {k : α → Check.M (Option (List Check.Field × St))}
    (safe : BodyHistory.Pass.Safe m)
    (next : ∀ t u, BeforeFields first a fs u (k t)) :
    BeforeFields first a fs b (m >>= k) := by
  intro run
  obtain ⟨t,u,head,tail⟩ := bindRun run
  exact (safe.progress head).trans (next t u tail)

open BodyHistory.Pass (Progress) in
/-- Generic specialization may extend the type table before the first field. -/
theorem recordStartProgress {i p args gs w s b fs first a}
    (run : (recordStart i p args gs w s).run b = .ok (some (fs,first),a)) : Progress true b first := by
  unfold recordStart at run
  extract_lets selfName stop named cont at run
  have got : ∀ arg u, BeforeFields first a fs u (named arg) := by
    intro arg u h
    unfold named stop at h
    split at h
    · obtain ⟨_,_,read,rest⟩ := bindRun h
      cases read
      split at rest
      · obtain ⟨_,_,get,loop⟩ := bindRun rest
        cases get
        obtain ⟨_,_,_,ret⟩ := bindRun loop
        cases ret
        exact .refl _
      · cases rest
    · cases h
  have _ih := BodyHistory.Pass.step i
  have more : ∀ arg u, BeforeFields first a fs u (cont arg) := by
    intro arg u
    unfold cont
    repeat' first
      | exact got _ _
      | (apply BeforeFields.bind; · checker_effect
         intro t m)
      | (split <;> (try simp only))
  revert run
  cases selfName with
  | none => exact BeforeFields.bind (by checker_effect) more
  | some n =>
    apply BeforeFields.bind
    · checker_effect
    intro t m
    cases t.body.owner with
    | none => exact BeforeFields.bind (by checker_effect) more
    | some ty => cases ty <;> exact BeforeFields.bind (by checker_effect) more

open BodyHistory.Pass (Progress) in
/-- A spread base is checked after every override, including shorthand fields. -/
theorem recordEndProgress {i p args gs w s b fs first a}
    (run : (recordStart i p args gs w s).run b = .ok (some (fs,first),a)) : Progress true b a := by
  have _ih := BodyHistory.Pass.step i
  refine BodyHistory.Pass.Safe.progress ?_ run
  unfold recordStart initializerStep
  checker_effect

open BodyHistory.Slots in
/-- An explicit field may itself own the selected slot. Protect the
input of the field loop without requiring the loop to avoid that slot. -/
theorem recordFirstSlots {i p args gs w s b fs first a} {k : Focus}
    (run : (recordStart i p args gs w s).run b = .ok (some (fs,first),a))
    (types : Good k args) (h : State k b) : State k first := by
  have _ih := BodyHistory.Slots.step i
  unfold recordStart at run
  extract_lets selfName stop named cont at run
  have got : ∀ arg u, State k u → (named arg).run u = .ok (some (fs,first),a) → State k first := by
    intro arg u held step
    unfold named stop at step
    split at step
    · obtain ⟨_,_,read,rest⟩ := bindRun step
      cases read
      split at rest
      · obtain ⟨_,_,get,loop⟩ := bindRun rest
        cases get
        obtain ⟨_,_,_,ret⟩ := bindRun loop
        cases ret
        exact held
      · cases rest
    · cases step
  let keeps (u : St) (m : Check.M (Option (List Check.Field × St))) :=
    State k u → m.run u = .ok (some (fs,first),a) → State k first
  have bind : ∀ {α} [Support α] {m : Check.M α} {u} {f : α → Check.M (Option (List Check.Field × St))},
      BodyHistory.Slots.Safe k m → (∀ t z, keeps z (f t)) → keeps u (m >>= f) := by
    intro α _ m u f safe next held step
    obtain ⟨t,z,pre,tail⟩ := bindRun step
    exact next t z (safe held pre).1 tail
  have more : ∀ arg u, keeps u (cont arg) := by
    intro arg u
    unfold cont
    repeat' first
      | exact got _ _
      | (apply bind; · checker_slots
         intro t m)
      | (split <;> (try simp only))
  suffices ∀ m, keeps b m → m.run b = .ok (some (fs,first),a) → State k first by
    refine this _ ?_ run
    cases selfName with
    | none => exact bind (by checker_slots) more
    | some n =>
      apply bind
      · checker_slots
      intro t m
      cases t.body.owner with
      | none => exact bind (by checker_slots) more
      | some ty => cases ty <;> exact bind (by checker_slots) more
  exact fun _ safe => safe h

open BodyHistory.Slots in
/-- Preserve a spread operand's incoming slot across generic
specialization and all overrides, including shorthand path checks. -/
theorem recordStartSlots {i p args gs w s b fs first a} {k : Focus}
    (run : (recordStart i p args gs w s).run b = .ok (some (fs,first),a))
    (types : Good k args) (fields : Good k gs) (h : State k b) : State k a := by
  have _ih := BodyHistory.Slots.step i
  have safe : BodyHistory.Slots.Safe k (recordStart i p args gs w s) := by
    unfold recordStart initializerStep
    checker_slots
  exact (safe h run).1

theorem Initializers.progress {i fs b gs z} (steps : Initializers i fs b gs z) :
    BodyHistory.Pass.Progress true b z := by
  induction steps with
  | nil => exact .refl _
  | cons _ checked _ ih =>
    exact (((BodyHistory.Pass.step i).exprAt _ _).progress checked).trans ih

/-- A named constructor can also use braces. Retain its actual lookup
so it cannot be confused with a struct initializer loop. -/
def BraceCtor (pre : Check.M (Option (List Check.Field × St))) (b : St)
    (i : Nat) (p : Path) (w : Option Check.Ty) (v : V) (z : St) : Prop :=
  ∃ a u j m, pre.run b = .ok (none,a) ∧
    (Check.resolveCtorAt i p w).run a = .ok (some (v.ty,j),u) ∧
    BodyHistory.Pass.Tables u z ∧ (Check.noteRes p.span (.ctor v.ty j)).run m = .ok ((),z)

/-- An ordinary initializer loop finishes the body. For a spread,
only the base expression remains. -/
def RowEnd (i : Nat) (base : Option SExpr) (t : Check.Ty) (a z : St) : Prop :=
  match base with
  | none => a = z
  | some x => ∃ y, (Check.exprAt i x (some t)).run a = .ok (y,z)

private def RowResult (i : Nat) (p : Path) (w : Option Check.Ty) (gs : List (Ident × Option SExpr))
    (base : Option SExpr) (pre : Check.M (Option (List Check.Field × St))) (b : St) (v : V) (z : St) : Prop :=
  (base = none ∧ BraceCtor pre b i p w v z) ∨
    ∃ fs first a, pre.run b = .ok (some (fs,first),a) ∧
      (∃ id, v.ty = .def_ id ∧ first.types[id]!.kind = .struct fs) ∧
      ((∀ x, (x,none) ∉ gs) → Initializers i fs first gs a ∧ (base = none → Covered fs gs)) ∧
      RowEnd i base v.ty a z

private def EndsWith (gs : List (Ident × Option SExpr)) (x : Check.M V)
    (pre : Check.M (Option (List Check.Field × St))) (b : St) (i : Nat) (p : Path) (w : Option Check.Ty)
    (base : Option SExpr) (v : V) (z : St) : Prop :=
  x.run b = .ok (v,z) → RowResult i p w gs base pre b v z

private theorem EndsWith.definition {k : Check.TypeDef → Check.M V}
    {h : Check.TypeDef → Check.M (Option (List Check.Field × St))} {gs b i p w base v z id}
    (next : ∀ ty, b.types[id]! = ty → EndsWith gs (k ty) (h ty) b i p w base v z) :
    EndsWith gs (Check.defOf id >>= k) (Check.defOf id >>= h) b i p w base v z :=
  next _ rfl

private theorem EndsWith.bind {α} {m : Check.M α} {k : α → Check.M V} {h : α → Check.M (Option (List Check.Field × St))}
    {gs b i p w base v z} (next : ∀ t a, EndsWith gs (k t) (h t) a i p w base v z) :
    EndsWith gs (m >>= k) (m >>= h) b i p w base v z := by
  intro run
  obtain ⟨t,a,head,tail⟩ := bindRun run
  unfold RowResult BraceCtor
  rw [StateT.run_bind,head,BodyHistory.okBind]
  exact next t a tail

set_option maxHeartbeats 800000 in
private theorem recordRun {i p args gs base s w b v z}
    (run : (Check.exprBodyAt (i+1) (.mk (.struct p args gs base) s) w).run b = .ok (v,z)) :
    ∃ j, i = j+1 ∧ RowResult j p w gs base (recordStart j p args gs w s) b v z := by
  rw [Check.exprBodyAt.eq_def] at run
  change (Check.structExprAt i p args gs base w s).run b = .ok (v,z) at run
  cases i with
  | zero => rw [Check.structExprAt.eq_def] at run; contradiction
  | succ j =>
    rw [Check.structExprAt.eq_def] at run
    dsimp -zeta only at run
    extract_lets expr pathExpr resolveCtor valueOf selfName given ctor named cont at run
    refine ⟨j,rfl,?_⟩
    unfold recordStart
    extract_lets preSelf stop preNamed preCont
    have pair : ∀ arg a, EndsWith gs (named arg) (preNamed arg) a j p w base v z := by
      intro arg a
      unfold named preNamed
      have fallback : ∀ st, (ctor ()).run st = .ok (v,z) → base = none ∧ BraceCtor (pure none) st j p w v z := by
        intro st bad
        unfold ctor at bad
        obtain ⟨choice,u,resolve,rest⟩ := bindRun bad
        split at rest
        · rename_i vt k
          cases base with
          | some => contradiction
          | none =>
            dsimp only at rest
            have tables : BodyHistory.Pass.Tables u z := by
              refine BodyHistory.Pass.Safe.tables ?_ rest
              have _ih := BodyHistory.Pass.step j
              intro lock r
              unfold valueOf expr pathExpr
              checker_effect
            obtain ⟨_,_,_,tail⟩ := bindRun rest
            obtain ⟨_,m,_,last⟩ := bindRun tail
            split at last
            · contradiction
            obtain ⟨_,_,note,ret⟩ := bindRun last
            cases ret
            exact ⟨rfl,st,u,k,m,rfl,resolve,tables,note⟩
        · contradiction
      split
      · rename_i id name
        apply EndsWith.definition
        intro ty eq
        cases kind : ty.kind <;> try exact fun h => Or.inl (fallback _ h)
        · rename_i decls
          intro run
          obtain ⟨acc,m,loop,last⟩ := bindRun run
          change (forIn gs ([] : List String) (initializerStep j id name decls)).run a = .ok (acc,m) at loop
          have init := fun full => initializerLoop full loop
          cases base with
          | some e =>
            obtain ⟨y,u,term,ret⟩ := bindRun last
            cases ret
            refine .inr ⟨decls,a,m,?_,⟨id,rfl,by rw [eq,kind]⟩,
              fun full => ⟨(init full).1,by simp⟩,y,term⟩
            rw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind]
            rw [loop]; rfl
          | none =>
            dsimp only at last
            split at last
            · contradiction
            rename_i missing
            cases last
            refine .inr ⟨decls,a,z,?_,⟨id,rfl,by rw [eq,kind]⟩,
              fun full => ⟨(init full).1,fun _ => covered full (init full).2 ?_⟩,rfl⟩
            · rw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind]
              rw [loop]; rfl
            · exact Option.eq_none_iff_forall_not_mem.mpr missing
      · simp only
        exact fun h => Or.inl (fallback _ h)
    have both : ∀ arg a, EndsWith gs (cont arg) (preCont arg) a j p w base v z := by
      intro arg a
      unfold cont preCont
      repeat' first
        | exact pair _ _
        | apply EndsWith.bind; intro t m
        | (split <;> (try rename_i eq; simp only [eq]))
    revert run
    rw [show preSelf = selfName from rfl]
    cases selfName with
    | none => exact EndsWith.bind both
    | some n =>
      apply EndsWith.bind
      intro t m
      cases t.body.owner with
      | none => exact EndsWith.bind both
      | some ty => cases ty <;> exact EndsWith.bind both

/-- Struct literals check every initializer before their spread. A
constructor with a spread fails before checking its arguments. -/
theorem spreadRun {i p args gs base s w b v z}
    (run : (Check.exprBodyAt (i+1) (.mk (.struct p args gs (some base)) s) w).run b = .ok (v,z)) :
    ∃ j, i = j+1 ∧ ∃ fs first a y, (recordStart j p args gs w s).run b = .ok (some (fs,first),a) ∧
      (∃ id, v.ty = .def_ id ∧ first.types[id]!.kind = .struct fs) ∧
      ((∀ x, (x,none) ∉ gs) → Initializers j fs first gs a) ∧
      (Check.exprAt j base (some v.ty)).run a = .ok (y,z) := by
  obtain ⟨j,rfl,result⟩ := recordRun run
  rcases result with ⟨bad,_⟩ | ⟨fs,first,a,start,row,steps,y,term⟩
  · contradiction
  exact ⟨j,rfl,fs,first,a,y,start,row,fun full => (steps full).1,term⟩

theorem ordinaryRun {i p args gs s w b v z}
    (run : (Check.exprBodyAt (i+1) (.mk (.struct p args gs none) s) w).run b = .ok (v,z))
    (full : ∀ x, (x,none) ∉ gs) :
    ∃ j, i = j+1 ∧ (BraceCtor (recordStart j p args gs w s) b j p w v z ∨
      ∃ fs first, (recordStart j p args gs w s).run b = .ok (some (fs,first),z) ∧
        (∃ id, v.ty = .def_ id ∧ first.types[id]!.kind = .struct fs) ∧
        Initializers j fs first gs z ∧ Covered fs gs) := by
  obtain ⟨j,rfl,result⟩ := recordRun run
  refine ⟨j,rfl,?_⟩
  rcases result with ⟨_,ctor⟩ | ⟨fs,first,a,start,row,steps,eq⟩
  · exact .inl ctor
  change a = z at eq
  subst a
  exact .inr ⟨fs,first,start,row,(steps full).1,(steps full).2 rfl⟩

theorem recordInitializers {i p args gs base s w b v z}
    (run : (Check.exprBodyAt (i+1) (.mk (.struct p args gs base) s) w).run b = .ok (v,z))
    (full : ∀ x, (x,none) ∉ gs)
    (ordinary : base = none → ∀ j, i = j+1 → ¬ BraceCtor (recordStart j p args gs w s) b j p w v z) :
    ∃ j, i = j+1 ∧ ∃ fs first a, (recordStart j p args gs w s).run b = .ok (some (fs,first),a) ∧
      (∃ id, v.ty = .def_ id ∧ first.types[id]!.kind = .struct fs) ∧
      Initializers j fs first gs a ∧ (base = none → Covered fs gs) ∧ RowEnd j base v.ty a z := by
  cases base with
  | none =>
    obtain ⟨j,rfl,fallback | ⟨fs,first,start,row,steps,all⟩⟩ := ordinaryRun run full
    · exact False.elim (ordinary rfl j rfl fallback)
    exact ⟨j,rfl,fs,first,z,start,row,steps,fun _ => all,rfl⟩
  | some x =>
    obtain ⟨j,rfl,fs,first,a,y,start,row,steps,term⟩ := spreadRun run
    exact ⟨j,rfl,fs,first,a,start,row,steps full,by simp,y,term⟩

theorem recordPreserves {i p args gs base s w b v z a}
    (run : (Check.exprBodyAt (i+2) (.mk (.struct p args gs base) s) w).run b = .ok (v,z))
    (term : RowEnd i base v.ty a z) : Preserves b a := by
  have lex := ((Lexical.step (i+2)).exprBodyAt _ _).run run
  have pass : BodyHistory.Pass.Effect true b z :=
    ((BodyHistory.Pass.step (i+2)).exprBodyAt _ _).run run
  have suffix : Preserves a z := by
    cases base with
    | none =>
      change a = z at term
      subst a
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | some x =>
      obtain ⟨_,check⟩ := term
      exact exprPreserves check
  obtain ⟨body,unit,owner,record,mode⟩ := suffix
  exact ⟨body.symm.trans lex.1, unit.symm.trans pass.cur, owner.symm.trans lex.2,
    record.symm.trans pass.record,mode.symm.trans pass.staticOnly⟩

/-- Both ways into an explicit field preserve its lexical scope.
The checker table can grow through instantiation, constructor
lookup, or evaluation of earlier entries. -/
theorem writtenPrefix {d b p args gs base sp w a key e f}
    (field : BodyRecords.WrittenField d b p args gs base sp w a key e f) :
    BodyHistory.Pass.Progress true b a ∧ Preserves b a := by
  obtain ⟨_,_,route,_,earlier,_,_,_⟩ := field
  obtain ⟨pre,body,caller⟩ := route.before
  have progress := pre.trans earlier.progress
  obtain ⟨same,owner⟩ := earlier.scope (by
    intro x y _ t u v z run
    have held := exprPreserves run
    exact ⟨held.1,held.2.2.1⟩)
  exact ⟨progress,same.trans body,progress.cur,owner.trans caller,progress.record,progress.staticOnly⟩

/-- A checked child passed through trAt. Its final index is the
budget for trAt, before any shortcut for a fixed-width literal. -/
inductive Slot (c : Cx) (parent : Span) :
    Nat → St → ExprKind → Option Check.Ty → Nat →
    Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | initializer {i b p args xs x e ys base w n v z fs first a m f t u}
      (run : (Check.exprBodyAt (i+2)
        (.mk (.struct p args (xs ++ (x,some e)::ys) base) parent) w).run b = .ok (v,z))
      (start : (recordStart i p args (xs ++ (x,some e)::ys) w parent).run b = .ok (some (fs,first),a))
      (term : RowEnd i base v.ty a z)
      (pre : Initializers i fs first xs m) (found : fs.find? (·.name == x.text) = some f)
      (checked : (Check.exprAt i e (some f.ty)).run m = .ok (t,u))
      (rest : Initializers i fs u ys a) :
      Slot c parent (i+4) b (.struct p args (xs ++ (x,some e)::ys) base) w n
        i m e (some f.ty) (n-2)
  /-- A written child of either construction route. Its prefix may
  contain shorthand checks and its suffix may write a variant tag. -/
  | written {i b p args gs base w n a key e f}
      (pos : BodyRecords.WrittenField i b p args gs base parent w a key e f) :
      Slot c parent (i+4) b (.struct p args gs base) w n i a e (some f.ty) (n-2)
  | spread {i b p args gs base w n v z a y first fs}
      (run : (Check.exprBodyAt (i+2) (.mk (.struct p args gs (some base)) parent) w).run b = .ok (v,z))
      (start : (recordStart i p args gs w parent).run b = .ok (some (fs,first),a))
      (term : (Check.exprAt i base (some v.ty)).run a = .ok (y,z)) :
      Slot c parent (i+4) b (.struct p args gs (some base)) w n i a base (some v.ty) n
  | fallback {i b test yes other w n u hint y a t v}
      (first : IfFirst i b w test yes other u hint y)
      (last : DirectElse other)
      (pos : ElsePosition i b w yes other u hint y a t v) :
      Slot c parent (i+4) b (.if_ test yes (some other)) w n i a other t n
  | entry {d b xs w n j s e t}
      (pos : RowPosition d b xs (mapWants w).1 (mapWants w).2 j s e t) :
      Slot c parent (d+3) b (.map xs) w n d s e t (n-1-j)
  | seq {d b xs w n j s t}
      (pos : ListPosition d xs b (seqWant w) j s t) :
      Slot c parent (d+4) b (.seq xs) w n d s xs[j]! t (n-1-j)
  | set {d b xs w n m j s t}
      (pos : ListPosition d xs b (setWant w) j s t)
      (budget : m = n ∨ m = n+1) :
      Slot c parent (d+4) b (.set xs) w n d s xs[j]! t (m-1-j)
  | member {i b w n l x xs sp k a t u hint j s h}
      (order : MemberOrder (i+4) b l (.mk (.set (x::xs)) sp) k a t u hint)
      (bits : bvAt c l.sp ≠ none)
      (pos : ListPosition i (x::xs) u (setWant hint) j s h) :
      Slot c parent (i+4+4) b (.binary .in_ l (.mk (.set (x::xs)) sp)) w n
        i s (x::xs)[j]! h (n-1-1-1-j)

variable {st b u : St} {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String}
  {r : BodyLimits.Root} {step : Bool} {c : Cx} {Γ : TyEnv} {d fuel : Nat}
  {x : SExpr} {w : Option Check.Ty}

/-- The indices give the depth of exprAt and the fuel of tr. No
expression check or result is an input to a root position. -/
inductive RootSite (rs : BodyLimits.RequestRoots st) (r : BodyLimits.Root) (b : St) :
    Bool → Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | predicate {x s} (body : r.fn.body = .mk [] x s) :
      RootSite rs r b false (checkDepth-1) b x (some .bool) 998
  | returned {u x s} (body : r.fn.body = .mk [] x s) (form : Ordinary x)
      (probe : (Check.actionCallAt (checkDepth-2) x).run b = .ok (none,u)) :
      RootSite rs r b true (checkDepth-2) u x (some rs.state) 998
  | guard {x s rest tail t} (body : r.fn.body = .mk (.require x s :: rest) tail t) :
      RootSite rs r b true (checkDepth-2) b x (some .bool) 998
  | firstLet {x p s rest tail t} (body : r.fn.body = .mk (.let_ p none x s :: rest) tail t) :
      RootSite rs r b false (checkDepth-1) b x none 997

private theorem rootSuffix {source} (entry : Entry rs step r b c source) {ss e s}
    (body : r.fn.body = .mk ss e s) :
    if step then ∃ a, (BodyStmt.steps (checkDepth-1) rs.state ss e).run b = .ok ((),a)
    else ∃ a v, (BodyStmt.values (checkDepth-1) (some .bool) ss e).run b = .ok (v,a) := by
  obtain ⟨start,finish,_,_,_,_,_,entered,run⟩ := entry.block
  cases step with
  | false =>
    obtain ⟨v,h,_⟩ := run
    rw [body,Check.block,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.blockRun] at h
    obtain ⟨_,_,first,loop,_⟩ := scopeRun h
    rw [entered] at first
    cases first
    obtain ⟨_,_,values,_⟩ := bindRun loop
    exact ⟨_,_,values⟩
  | true =>
    change (Check.stepBlock r.fn.body rs.state).run start = .ok ((),finish) at run
    rw [body,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.stepBlockRun] at run
    obtain ⟨_,_,first,loop,_⟩ := scopeRun run
    rw [entered] at first
    cases first
    exact ⟨_,loop⟩

/-- A successful expression check at a slot covered by the statement
suffix theorem. The witness uses the post-expectedV state, before
binding the pattern or continuing with the next statement. -/
def SuffixSlot (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (b : St) (x : SExpr) (w : Option Check.Ty) : Prop :=
  ∃ y z, (Check.exprAt d x w).run b = .ok (y,z) ∧
    ∃ tail act i s xs k Γ, BodyStmt.StmtPath rs tail act i s xs k Γ c ∧
      BodyStmt.SlotInSuffix x z (if act then rs.state else .bool) tail act i s xs

private theorem suffixRun {tail xs n}
    (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) :
    if step then ∃ a, (BodyStmt.steps d rs.state xs tail).run b = .ok ((),a)
    else ∃ a v, (BodyStmt.values d (some .bool) xs tail).run b = .ok (v,a) := by
  induction path with
  | root entry body => exact rootSuffix entry body
  | suffix _ head _ ih =>
    cases step <;> simp only [Bool.false_eq_true,↓reduceIte] at head ih ⊢
    · obtain ⟨_,_,run⟩ := ih
      obtain ⟨_,first,rest⟩ := BodyStmt.valuesCons run
      rw [head] at first
      cases first
      exact ⟨_,_,rest⟩
    · obtain ⟨_,run⟩ := ih
      obtain ⟨_,first,rest⟩ := BodyStmt.stepsCons run
      rw [head] at first
      cases first
      exact ⟨_,rest⟩

/-- Predicate tails retain their actual check after any binding prefix. -/
theorem SuffixSlot.predicate {n}
    (site : BodyStmt.StmtReached rs false d b [] x n Γ c) :
    SuffixSlot rs c d b x (some .bool) := by
  obtain ⟨_,_,run⟩ := suffixRun site.path
  simp only [BodyStmt.values,List.forIn_nil,pure_bind] at run
  exact ⟨_,_,run,_,_,_,_,_,_,_,site.path,.result rfl run⟩

/-- The guard's scrutinee is recorded before the pattern extends the scope. -/
theorem SuffixSlot.guardLet {p s ss tail n}
    (site : BodyStmt.StmtReached rs true (d+1) b (.requireLet p x s :: ss) tail n Γ c) :
    SuffixSlot rs c d b x none := by
  obtain ⟨_,run⟩ := suffixRun site.path
  obtain ⟨_,head,_⟩ := BodyStmt.stepsCons run
  rw [Check.stepStmtAt] at head
  obtain ⟨_,_,rhs,_⟩ := bindRun head
  exact ⟨_,_,rhs,_,_,_,_,_,_,_,site.path,.matching rhs⟩

theorem rootTrace (entry : Entry rs step r b c (.graph g model))
    (pos : RootSite rs r b step d u x w fuel) :
    ∃ v a, Traced d u x w v a := by
  cases pos with
  | predicate body =>
    obtain ⟨_,_,suffix⟩ := rootSuffix entry body
    simp only [BodyStmt.values,List.forIn_nil,pure_bind] at suffix
    exact ⟨_,_,traceExpr suffix⟩
  | returned body form probe =>
    obtain ⟨_,run⟩ := rootSuffix entry body
    simp only [BodyStmt.steps,List.forIn_nil,pure_bind] at run
    obtain ⟨_,rhs⟩ := returnedValue form probe run
    exact ⟨_,_,traceExpr rhs⟩
  | @guard x sp _ _ _ body =>
    obtain ⟨_,suffix⟩ := rootSuffix entry body
    obtain ⟨_,head,_⟩ := BodyStmt.stepsCons suffix
    obtain ⟨_,test⟩ := BodyStmt.guardRun (sp := sp) (d := checkDepth-2) head
    exact ⟨_,_,traceExpr test⟩
  | @firstLet x _ sp _ _ _ body =>
    obtain ⟨_,_,suffix⟩ := rootSuffix entry body
    obtain ⟨_,head,_⟩ := BodyStmt.valuesCons suffix
    obtain ⟨_,_,⟨_,_,_,ann,run,_⟩⟩ := BodyStmt.rhsRun (sp := sp) head
    cases ann
    exact ⟨_,_,traceExpr run⟩

/-- Use the recording input of the checked graph, retaining
the entire checker state at entry, including its substitutions. -/
theorem replayEntry (checked : Check.checkModel g model true = .ok st)
    (entry : Entry rs step r b c (.graph g model)) : Entry rs step r b c := by
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  have same : BodyEntry.Recording.input st .fromState =
      BodyEntry.Recording.input st (.graph g model) := by
    rw [BodyEntry.Recording.input,BodyEntry.Recording.input,h.input,BodyStmt.replayInput h]
  obtain ⟨start,finish,committed,rest⟩ := entry.block
  refine ⟨entry.requested,entry.installed,start,finish,⟨?_,?_⟩,rest⟩
  · obtain ⟨s,info,last,input,run,out⟩ := committed.recorded
    exact ⟨s,info,last,same.trans input,run,out⟩
  · rw [BodyEntry.entryAt,same]
    exact committed.atEntry

/-- Both non-action root positions have statement slots. The root
path has no preceding target bindings, so it can use the empty
environment. The source entry and the actual RHS run are fixed. -/
theorem RootSite.suffixSlot (checked : Check.checkModel g model true = .ok st)
    (entry : Entry rs false r b c (.graph g model))
    (pos : RootSite rs r b false d u x w fuel) : SuffixSlot rs c d u x w := by
  obtain ⟨_,_,_,_,_,rfl,trace⟩ := rootTrace entry pos
  obtain ⟨_,_,_,run⟩ := trace.continuation
  have replay := replayEntry checked entry
  cases pos with
  | predicate body =>
    exact ⟨_,_,run,_,_,_,_,_,_,(fun _ => none),.root replay body,.result rfl run⟩
  | firstLet body =>
    exact ⟨_,_,run,_,_,_,_,_,_,(fun _ => none),.root replay body,.value rfl run⟩

structure Frame (st b : St) (Γ : TyEnv) (c : Cx) : Prop where
  scope : Scope b Γ c
  finalState : c.st = st
  unit : b.cur = c.unit
  owner : b.within = some c.key
  recording : b.record = true
  ordinary : b.staticOnly = false

/-- State binding changes the local environment and keeps the caller. -/
theorem requestedCaller (req : Requested rs step r c) :
    c.st = st ∧ c.unit = r.unit ∧ c.key = r.key := by
  suffices c = Cx.forCall st r.unit r.key r.fn.name.text ∨
      c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn by
    rcases this with rfl | rfl
    · exact ⟨rfl,rfl,rfl⟩
    · unfold Cx.bindState; split <;> exact ⟨rfl,rfl,rfl⟩
  cases step with
  | false => exact .inr req.2
  | true =>
    rcases req with ⟨_,_,cx⟩ | ⟨_,_,cx⟩
    · exact .inl cx
    · exact .inr cx

/-- Action positions not supplied by SlotInSuffix. The path fixes the
checker input and the remaining statements before any slot is read. -/
inductive ActionSlot (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat) (b : St) (x : SExpr) :
    Option Check.Ty → Prop where
  | guard {tail sp xs n Γ}
      (path : BodyStmt.StmtPath rs tail true (d+1) b (.require x sp :: xs) n Γ c) :
      ActionSlot rs c d b x (some .bool)
  | returned {start n Γ}
      (path : BodyStmt.StmtPath rs x true (d+1) start [] n Γ c)
      (ordinary : Ordinary x)
      (miss : (Check.actionCallAt d x).run start = .ok (none,b)) :
      ActionSlot rs c d b x (some rs.state)

theorem ActionSlot.rootGuard {sp xs tail s}
    (checked : Check.checkModel g model true = .ok st)
    (entry : Entry rs true r b c (.graph g model))
    (body : r.fn.body = .mk (.require x sp :: xs) tail s) :
    ActionSlot rs c (checkDepth-2) b x (some .bool) :=
  .guard (Γ := fun _ => none) (.root (replayEntry checked entry) body)

theorem ActionSlot.rootReturn {s}
    (checked : Check.checkModel g model true = .ok st)
    (entry : Entry rs true r b c (.graph g model))
    (body : r.fn.body = .mk [] x s) (ordinary : Ordinary x)
    (miss : (Check.actionCallAt (checkDepth-2) x).run b = .ok (none,u)) :
    ActionSlot rs c (checkDepth-2) u x (some rs.state) :=
  .returned (Γ := fun _ => none) (.root (replayEntry checked entry) body) ordinary miss

private theorem statementState {tail xs n}
    (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) : c.st = st := by
  induction path with
  | root entry _ => exact (requestedCaller entry.requested).1
  | suffix _ _ move ih => exact (congrArg Cx.st (BodyStmt.moveCaller move)).trans ih

/-- These are the enclosing full checks at which a nested occurrence
can be connected to the committed statement path. -/
inductive Boundary (rs : BodyLimits.RequestRoots st) (c : Cx) :
    Nat → St → SExpr → Option Check.Ty → Prop where
  | predicate {d b x n Γ} (path : BodyStmt.StmtPath rs x false d b [] n Γ c) :
      Boundary rs c d b x (some .bool)
  | binding {d b x n Γ p sp xs tail}
      (path : BodyStmt.StmtPath rs tail false d b (.let_ p none x sp :: xs) n Γ c) :
      Boundary rs c d b x none
  | action {d : Nat} {b x w} (site : ActionSlot rs c d b x w) : Boundary rs c d b x w
  | matching {d b x n Γ p sp xs tail}
      (path : BodyStmt.StmtPath rs tail true (d+1) b (.requireLet p x sp :: xs) n Γ c) :
      Boundary rs c d b x none

theorem RootSite.boundary (checked : Check.checkModel g model true = .ok st)
    (entry : Entry rs step r b c (.graph g model))
    (pos : RootSite rs r b step d u x w fuel) : Boundary rs c d u x w := by
  cases pos with
  | predicate body => exact .predicate (Γ := fun _ => none) (.root (replayEntry checked entry) body)
  | firstLet body => exact .binding (Γ := fun _ => none) (.root (replayEntry checked entry) body)
  | guard body => exact .action (.rootGuard checked entry body)
  | returned body ordinary miss => exact .action (.rootReturn checked entry body ordinary miss)

theorem Boundary.checked (root : Boundary rs c d b x w) :
    ∃ v z, (Check.exprAt d x w).run b = .ok (v,z) := by
  cases root with
  | predicate path =>
    obtain ⟨_,_,run⟩ := suffixRun path
    exact ⟨_,_,run⟩
  | @binding _ _ _ sp _ _ path =>
    obtain ⟨_,_,run⟩ := suffixRun path
    obtain ⟨_,head,_⟩ := BodyStmt.valuesCons run
    obtain ⟨_,_,⟨_,_,_,ann,rhs,_⟩⟩ := BodyStmt.rhsRun (sp := sp) head
    cases ann
    exact ⟨_,_,rhs⟩
  | matching path =>
    obtain ⟨_,run⟩ := suffixRun path
    obtain ⟨_,head,_⟩ := BodyStmt.stepsCons run
    rw [Check.stepStmtAt] at head
    obtain ⟨_,_,rhs,_⟩ := bindRun head
    exact ⟨_,_,rhs⟩
  | action site =>
    cases site with
    | @guard _ sp _ _ _ path =>
      obtain ⟨_,run⟩ := suffixRun path
      obtain ⟨_,head,_⟩ := BodyStmt.stepsCons run
      obtain ⟨_,test⟩ := BodyStmt.guardRun (d := d) (sp := sp) head
      exact ⟨_,_,test⟩
    | returned path ordinary miss =>
      obtain ⟨_,run⟩ := suffixRun path
      simp only [BodyStmt.steps,List.forIn_nil,pure_bind] at run
      obtain ⟨_,rhs⟩ := returnedValue ordinary miss run
      exact ⟨_,_,rhs⟩

theorem Boundary.committed {e} (h : BodyHistory.History g model st)
    (selected : BodyLimits.roots st = .ok rs) (root : Boundary rs c d b e w)
    (p : Nested d b e w x u) :
    c.st = st ∧ ∃ i q, BodyHistory.At h i q ∧ SavedAddress q x u st := by
  cases root with
  | predicate path => exact ⟨statementState path,committedPredicate h selected path p⟩
  | binding path => exact ⟨statementState path,committedLet h selected path p⟩
  | matching path => exact ⟨statementState path,committedMatching h selected path p⟩
  | action site =>
    cases site with
    | guard path => exact ⟨statementState path,committedGuard h selected path p⟩
    | returned path ordinary miss =>
      exact ⟨statementState path,committedReturn h selected path ordinary miss p⟩

theorem ActionSlot.committed (h : BodyHistory.History g model st)
    (selected : BodyLimits.roots st = .ok rs) (site : ActionSlot rs c d b x w) :
    c.st = st ∧ ∃ y z, (Check.exprAt d x w).run b = .ok (y,z) ∧
      ∃ i q, BodyHistory.At h i q ∧ BodyHistory.Slots.Committed q x z st := by
  have root := Boundary.action site
  obtain ⟨_,_,run⟩ := root.checked
  obtain ⟨state,i,q,pos,saved⟩ := root.committed h selected (.here run)
  exact ⟨state,_,_,run,i,q,pos,saved.full run⟩

/-- Use the committed visit for this exact graph. Coverage alone may
identify a later invocation of the same key. -/
theorem entryFrame (h : BodyHistory.History g model st)
    (selected : BodyLimits.roots st = .ok rs) (entry : Entry rs step r b c (.graph g model))
    (scope : Scope b Γ c) : Frame st b Γ c := by
  obtain ⟨start,_,committed,unit,owner,_,_,entered,_⟩ := entry.block
  obtain ⟨_,found,_⟩ := BodySound.requestedArity entry.requested
  obtain ⟨_,_,pos,key⟩ := BodyHistory.callableCoverage h selected found
  obtain ⟨_,_,visit,_,first,_⟩ := (BodySound.dispatch pos).2
  rw [key] at first
  rw [BodyEntry.entryUnique committed first] at entered unit owner
  have flags := BodyHistory.Pass.modesAt visit
  rw [BodyStmt.replayInput h] at flags
  have identity := requestedCaller entry.requested
  cases entered
  exact ⟨scope,identity.1,unit.trans identity.2.1.symm,
    owner.trans (congrArg some identity.2.2.symm),congrArg Prod.fst flags,congrArg (·.2.1) flags⟩

theorem Frame.transport (frame : Frame st b Γ c) (keep : Preserves b u) : Frame st u Γ c := by
  obtain ⟨body,unit,owner,recFlag,stat⟩ := keep
  refine ⟨?_,frame.finalState,unit.trans frame.unit,owner.trans frame.owner,
    recFlag.trans frame.recording,stat.trans frame.ordinary⟩
  constructor
  · rw [body]; exact frame.scope.receiver
  · rw [body]; exact frame.scope.visible

/-- Resolving the annotation may populate caches. The RHS starts in
the resulting state with the same lexical and recording context. -/
theorem annotationPreserves {n s t w} {ann : Option TypeExpr}
    (read : (ann.mapM (Check.tyAt n)).run s = .ok (w,t)) : Preserves s t := by
  have pass := BodyBindings.annotationPass read
  have lex : t.body = s.body ∧ t.within = s.within := by
    cases ann with
    | none => cases read; exact ⟨rfl,rfl⟩
    | some te =>
      rw [Option.mapM_some,← bind_pure_comp] at read
      obtain ⟨_,_,ty,ret⟩ := BodyHistory.bindRun read
      cases ret
      exact ((Lexical.step n).tyAt te).run ty
  exact ⟨lex.1,pass.cur,lex.2,pass.record,pass.staticOnly⟩

section
variable {p : Pattern} {ann : BodyStmt.Ann} {s : Span} {xs : List SStmt} {tail : SExpr} {n : Nat}

/-- A checked value RHS has both a statement slot after expectedV and
an intrinsic type observation before it. The two states can differ. -/
def RhsHistory (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (b : St) (x : SExpr) (w : Option Check.Ty) : Prop :=
  SuffixSlot rs c d b x w ∧
  ∃ i raw a y z, d = i+2 ∧
    (Check.exprInnerAt (i+1) x w).run b = .ok (raw,a) ∧
    (Check.expectedV x raw w).run a = .ok (y,z) ∧ TypeAt c x.sp a

private theorem rhsHistory {act i ss y z} {a : St}
    (selected : BodyLimits.roots st = .ok rs)
    (site : BodyStmt.StmtReached rs act i b ss tail n Γ c)
    (record : a.record = true) (unit : a.cur = c.unit) (owner : a.within = some c.key)
    (rhs : (Check.exprAt d x w).run a = .ok (y,z))
    (slot : BodyStmt.SlotInSuffix x z (if act then rs.state else .bool) tail act i b ss) :
    RhsHistory rs c d a x w := by
  refine ⟨⟨_,_,rhs,_,_,_,_,_,_,_,site.path,slot⟩,?_⟩
  have keep := site.survives selected slot
  obtain ⟨j,raw,_,rfl,trace⟩ := traceExpr rhs
  obtain ⟨m,inner,meet,_⟩ := trace.continuation
  have exit : ExitSlot c m x raw w := .inr ⟨y,z,meet,fun on => (keep.1 on).2,keep.2⟩
  obtain ⟨_,cur,key,active,_⟩ := innerPreserves inner
  exact ⟨j,raw,m,y,z,rfl,inner,meet,exit.typeAt
    ⟨⟨active.trans record,cur.trans unit⟩,key.trans owner⟩ (innerSlot inner)⟩

/-- The RHS starts after its actual annotation, even when the annotation
has populated a cache. Recover the binding from the reached suffix. -/
theorem valueLetHistory (selected : BodyLimits.roots st = .ok rs)
    (site : BodyStmt.StmtReached rs false d b (.let_ p ann x s :: xs) tail n Γ c) :
    ∃ w u, (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧ RhsHistory rs c d u x w := by
  obtain ⟨_,_,run⟩ := suffixRun site.path
  obtain ⟨_,head,_⟩ := BodyStmt.valuesCons run
  obtain ⟨_,_,⟨_,_,_,read,rhs,_⟩⟩ := BodyStmt.rhsRun (sp := s) head
  obtain ⟨_,cur,key,active,_⟩ := annotationPreserves read
  exact ⟨_,_,read,rhsHistory selected site (active.trans site.frame.recording)
    (cur.trans site.frame.unit) (key.trans site.frame.owner) rhs (.value read rhs)⟩

/-- A non-draw action let can bind a call instead of a value. Only a
negative probe supplies the starting state of the expression check. -/
theorem actionLetHistory (selected : BodyLimits.roots st = .ok rs)
    (site : BodyStmt.StmtReached rs true (d+1) b (.let_ p ann x s :: xs) tail n Γ c)
    (ordinary : ∀ path fn name arg, x.k = .call (.mk (.path path) fn) [.mk name arg] →
      Check.pathText path ≠ "one_of") :
    ∃ w u, (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧
      ((∃ call z, (Check.actionCallAt d x).run u = .ok (some call,z)) ∨
       ∃ a, (Check.actionCallAt d x).run u = .ok (none,a) ∧ RhsHistory rs c d a x w) := by
  obtain ⟨_,run⟩ := suffixRun site.path
  obtain ⟨_,head,_⟩ := BodyStmt.stepsCons run
  cases BodyStmt.actionHead (site.plain selected) head with
  | step read intro =>
    refine ⟨_,_,read,?_⟩
    cases intro with
    | choice draw one =>
      obtain ⟨_,eq⟩ := draw
      exact False.elim (ordinary _ _ _ _ eq one)
    | action probe | destruct probe => exact .inl ⟨_,_,probe⟩
    | value probe rhs =>
      obtain ⟨_,cur,key,active,_⟩ := annotationPreserves read
      obtain ⟨_,cur',key',active',_⟩ := probePreserves probe
      exact .inr ⟨_,probe,rhsHistory selected site
        (active'.trans (active.trans site.frame.recording))
        (cur'.trans (cur.trans site.frame.unit)) (key'.trans (key.trans site.frame.owner))
        rhs (.step ordinary read probe rhs)⟩

end

def minusCost (x : SExpr) : Nat :=
  match x.k with | .bitVec _ => 1 | _ => 2

/-- Ordinary equality translates the left operand directly. All other
operands pass through trAt, costing one extra unit of fuel. -/
def equalityFuel (c : Cx) (l r : SExpr) (n : Nat) (left : Bool) : Nat :=
  if left && (bvAt c l.sp <|> bvAt c r.sp).isNone then n-2 else n-3

/-- The two numerical branches of <= and the subset branch all
translate both children at an expected type. -/
def comparisonFuel (op : BinaryOp) (c : Cx) (l r : SExpr) (n : Nat) (left : Bool) : Nat :=
  if left then
    match op with
    | .le => n-3
    | _ => equalityFuel c l r n true
  else n-3

/-- At an expected bit width trAt can construct a literal directly.
Such a key need not have fuel for an additional value visit. -/
inductive BVLiteral : Ty → SExpr → Prop where
  | pos {s w i sp} : BVLiteral (.bv s w) (.mk (.int i) sp)
  | neg {s w i sp p} : BVLiteral (.bv s w) (.mk (.unary .neg (.mk (.int i) p)) sp)

/-- Only destinations mentioning Nat take the extra trDest path. The
scan proves replay succeeds. This test only classifies the result. -/
def DirectAnn (c : Cx) (ann : Option TypeExpr) (e : SExpr) : Prop :=
  ∀ te t, ann = some te → BodyLimits.PlainReplay c te e t → mentionsNat t = false

/-- The translator observes the effective type through its layout.
An Int to Nat write may change the recorded type without changing it. -/
def RecordedLayout (c : Cx) (sp : Span) (τ : Ty) : Prop :=
  (c.tyAtRec c.unit sp >>= Front.lay c.st Front.layDepth) = some τ

/-- Extra fuel between trLetValue and the RHS value. A destination
spends one unit on trDest and another on trAt. Classify using the
scanner's replay and the effective layout, before translating a term. -/
inductive NameRoute (c : Cx) (e : SExpr) : Option TypeExpr → Nat → Prop where
  | direct {ann} (plain : DirectAnn c ann e) : NameRoute c e ann 0
  | destination {te t σ} (hit : BodyLimits.PlainReplay c te e t)
      (nat : mentionsNat t = true) (layout : Front.lay c.st Front.layDepth t = some σ)
      (read : RecordedLayout c e.sp σ) : NameRoute c e (some te) 2

inductive NamedLets : Cx → List SStmt → Prop where
  | nil {c : Cx} : NamedLets c []
  | cons {c : Cx} {x : Ident} {q p ann e s ss extra} (route : NameRoute c e ann extra)
      (rest : NamedLets (c.bind x.text) ss) :
      NamedLets c (.let_ (.mk (.path ⟨[x],q⟩) p) ann e s :: ss)

/-- Every let initializer is checked before the pattern extends
either environment. The annotation controls the extra trDest cost. -/
inductive NameVisit (d : Nat) (tail : SExpr) (want : Option Check.Ty) :
    Cx → St → List SStmt → Nat → Cx → St → SExpr → Option Check.Ty → Nat → Prop where
  | tailValue {c b n} : NameVisit d tail want c b [] n c b tail want (n-1)
  | rhs {c b n p ann e s ss u w extra}
      (route : NameRoute c e ann extra)
      (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,u)) :
      NameVisit d tail want c b (.let_ p ann e s :: ss) n
        c u e w (n-2-extra)
  | later {c : Cx} {b n p ann e s ss m cx a y w k Γ cost Δ next}
      (head : (BodyStmt.binding d (.let_ p ann e s)).run b = .ok ((),m))
      (move : BodyStmt.Move Γ c (n-3) m false (.let_ p ann e s) cost Δ next)
      (pos : NameVisit d tail want next m ss (n-cost) cx a y w k) :
      NameVisit d tail want c b (.let_ p ann e s :: ss) n cx a y w k

/-- Keep the reverse name correspondence produced by the same arm
selection as the scan. A flat pick alone does not identify the source
row when two arms have syntactically identical bodies. -/
structure SelectedArmScan (j : Nat) (c : Cx) (k n : Nat) (e : SExpr) (a m : St) (cx : Cx) : Prop where
  seen : BodyLimits.AtTypeScan j c (k+1) e
  smaller : k+1 < n
  reflects : (∀ name, BodyBindings.visible a name = none → c.locals.lookup name = none) →
    ∀ name, BodyBindings.visible m name = none → cx.locals.lookup name = none

/-- A path starts in an actual recording, with the very graph that
supplies the selected entry. Child edges retain the parent occurrence. -/
inductive VisitPath (rs : BodyLimits.RequestRoots st) :
    Cx → Bool → Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | root {c : Cx} {g m step r b d u x w fuel}
      (checked : Check.checkModel g m true = .ok st)
      (entry : Entry rs step r b c (.graph g m))
      (pos : RootSite rs r b step d u x w fuel) :
      VisitPath rs c true d u x w fuel
  /-- Statement induction also visits these positions after a prefix.
  The suffix fixes both the checker input and the remaining fuel. -/
  | predicate {c : Cx} {i b x n Γ} (site : BodyStmt.StmtReached rs false i b [] x n Γ c) :
      VisitPath rs c true i b x (some .bool) n
  | returned {c : Cx} {i b z x n Γ} (site : BodyStmt.StmtReached rs true (i+1) b [] x (n+1) Γ c)
      (ordinary : Ordinary x) (probe : (Check.actionCallAt i x).run b = .ok (none,z)) :
      VisitPath rs c true i z x (some rs.state) n
  | guard {c : Cx} {i b x s ss tail n Γ}
      (site : BodyStmt.StmtReached rs true (i+1) b (.require x s :: ss) tail (n+1) Γ c) :
      VisitPath rs c true i b x (some .bool) n
  | guardLet {c : Cx} {i b p x s ss tail n Γ}
      (site : BodyStmt.StmtReached rs true (i+1) b (.requireLet p x s :: ss) tail n Γ c) :
      VisitPath rs c true i b x none n
  | seqFilter {c : Cx} {i b w k x f s a}
      (parent : VisitPath rs c true (i+3) b (.mk (.seqOf x [] (some f)) s) w (k+3))
      (plain : c.wantAtRec c.unit s = none) (enter : Check.enter.run b = .ok ((),a)) :
      VisitPath rs c.deeper true i a f (some .bool) k
  | seqValue {c : Cx} {i b w k x filter s a u y m σ}
      (parent : VisitPath rs c true (i+3) b (.mk (.seqOf x [] filter) s) w (k+3))
      (plain : c.wantAtRec c.unit s = none) (enter : Check.enter.run b = .ok ((),a))
      (guard : FilterRun i a filter u)
      (checked : (Check.exprAt i x (seqWant w)).run u = .ok (y,m))
      (layout : Front.lay st Front.layDepth y.ty = some σ) (visit : ¬ BVLiteral σ x) :
      VisitPath rs c.deeper true i u x (seqWant w) k
  | ifGuard {c : Cx} {i b test yes other s w n a x u hint}
      (parent : VisitPath rs c true (i+4) b (.mk (.if_ test yes (some other)) s) w (n+2))
      (plain : c.wantAtRec c.unit s = none)
      (start : IfPrefix i b w test yes other a hint)
      (checked : (Check.exprAt i test (some .bool)).run a = .ok (x,u)) :
      VisitPath rs c true i a test (some .bool) n
  | ifElseTail {c : Cx} {i b test yes tail p q s w n u hint y a t v}
      (parent : VisitPath rs c true (i+4) b
        (.mk (.if_ test yes (some (.mk (.block (.mk [] tail p)) q))) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) (wrapper : c.wantAtRec c.unit q = none)
      (first : IfFirst i b w test yes (.mk (.block (.mk [] tail p)) q) u hint y)
      (pos : ElsePosition i b w yes (.mk (.block (.mk [] tail p)) q) u hint y a t v) :
      VisitPath rs c true i a tail t (n-3)
  | ifThen {c : Cx} {d j b test ss tail p other s w n u hint v a cx z y t k}
      (parent : VisitPath rs c true (d+3) b (.mk (.if_ test (.mk ss tail p) (some other)) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) (depth : d = (j+1)+1)
      (first : IfFirst (j+1) b w test (.mk ss tail p) other u hint v)
      (enter : Check.enter.run u = .ok ((),a))
      (pos : NameVisit j tail hint c a ss (n-1) cx z y t k) :
      VisitPath rs cx true j z y t k
  | blockChild {c : Cx} {i b w n ss tail p s a cx u y t k}
      (parent : VisitPath rs c true (i+4) b (.mk (.block (.mk ss tail p)) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none)
      (enter : Check.enter.run b = .ok ((),a))
      (pos : NameVisit i tail w c a ss n cx u y t k) :
      VisitPath rs cx true i u y t k
  | stored {c : Cx} {i b w n x f s}
      (parent : VisitPath rs c true (i+3) b (.mk (.field x f) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) (field : c.resAtRec c.unit f.span = none) :
      VisitPath rs c true i b x none (n-1)
  | item {c : Cx} {i b w n xs s u e t m}
      (parent : VisitPath rs c true (i+3) b (.mk (.tuple xs) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none)
      (pos : Element i b xs (tupleWants xs w) n u e t m) :
      VisitPath rs c true i u e t m
  | argument {c : Cx} {i b kind sp w n d a x t m y z τ}
      (parent : VisitPath rs c true i b (.mk kind sp) w (n+1))
      (plain : c.wantAtRec c.unit sp = none)
      (pos : Slot c sp i b kind w n d a x t m)
      (checked : (Check.exprAt d x t).run a = .ok (y,z))
      (layout : Front.lay st Front.layDepth y.ty = some τ)
      (visit : ¬ BVLiteral τ x) :
      VisitPath rs c true d a x t (m-1)
  /-- An explicit field keeps its checker position and budget under
  the temporary used to project inherited fields from a computed base. -/
  | heldField {c : Cx} {i b p args gs base sp w n j a e t}
      (parent : VisitPath rs c true i b (.mk (.struct p args gs (some base)) sp) w (n+1))
      (plain : c.wantAtRec c.unit sp = none)
      (pos : Slot c sp i b (.struct p args gs (some base)) w n j a e t (n-2))
      (direct : VisitPath rs c true j a e t (n-2-1)) :
      VisitPath rs c.deeper true j a e t (n-2-1)
  /-- The guarded #493 branch checks the same row value at the same
  fuel under a fresh binding for the map prefix and the new key. -/
  | guarded {c : Cx} {d b xs w n sp j a e t}
      (parent : VisitPath rs c true (d+3) b (.mk (.map xs) sp) w (n+1))
      (plain : c.wantAtRec c.unit sp = none)
      (pos : RowPosition d b xs (mapWants w).1 (mapWants w).2 j a e t)
      (value : xs[j]?.map Prod.snd = some e)
      (direct : VisitPath rs c true d a e t (n-1-j-1)) :
      VisitPath rs c.deeper true d a e t (n-1-j-1)
  | component {c : Cx} {i b w n x j js s}
      (parent : VisitPath rs c true (i+3) b (.mk (.component x j js) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) :
      VisitPath rs c true i b x none (n-1)
  | scrutinee {c : Cx} {i b w n x arms s}
      (parent : VisitPath rs c true (i+3) b (.mk (.match_ x arms) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) :
      VisitPath rs c true i b x none n
  | indexed {c : Cx} {i b w n x key s}
      (parent : VisitPath rs c true (i+3) b (.mk (.index x key) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) :
      VisitPath rs c true i b x none n
  | indexKey {c : Cx} {i b w n x key s base a t k κ}
      (parent : VisitPath rs c true (i+3) b (.mk (.index x key) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none)
      (checked : (Check.exprAt i x none).run b = .ok (base,a))
      (domain : Domain t base.ty k) (layout : Front.lay st Front.layDepth k = some κ)
      (visit : ¬ BVLiteral κ key) :
      VisitPath rs c true i a key (some k) (n-1)
  | endpoint {c : Cx} {i b w n lo hi incl s u x}
      (parent : VisitPath rs c true (i+3) b (.mk (.range lo hi incl) s) w n)
      (plain : c.wantAtRec c.unit s = none)
      (child : (x = lo ∧ u = b) ∨
        (x = hi ∧ ∃ a, (Check.exprAt i lo (some .int)).run b = .ok (a,u))) :
      VisitPath rs c true i u x (some .int) (n-2)
  | negated {c : Cx} {i b w n e s}
      (parent : VisitPath rs c true (i+3) b (.mk (.unary .not e) s) w n)
      (plain : c.wantAtRec c.unit s = none) :
      VisitPath rs c true i b e none (n-2)
  | minus {c : Cx} {i b w n e s a u}
      (parent : VisitPath rs c true (i+3) b (.mk (.unary .neg e) s) w n)
      (plain : c.wantAtRec c.unit s = none)
      (evaluated : (Check.exprAt i e none).run b = .ok (a,u))
      (nonliteral : ∀ k, e.k ≠ .int k) :
      VisitPath rs c true i b e none (n - minusCost e)
  | operand {c : Cx} {i b w n op l r s ty u e t left}
      (parent : VisitPath rs c true (i+6) b (.mk (.binary op l r) s) w n)
      (kind : Paired op l) (plain : c.wantAtRec c.unit s = none)
      (checked : CheckedPair i b l r ty) (pos : PairPosition i b l r left u e t) :
      VisitPath rs c true i u e t (n-3)
  | compared {c : Cx} {i b w n op l r s p q a u e t left}
      (parent : VisitPath rs c true (i+6) b (.mk (.binary op l r) s) w n)
      (kind : ComparisonOp op) (plain : c.wantAtRec c.unit s = none)
      (checked : PairOrder i b l r p q a) (pos : PairPosition i b l r left u e t) :
      VisitPath rs c true i u e t (comparisonFuel op c l r n left)
  /-- Subset evaluates its left operand under the right set's
  temporary. The checker input and comparison fuel are unchanged. -/
  | subset {c : Cx} {i b w n l r s p q a u hint v z t}
      (parent : VisitPath rs c true (i+6) b (.mk (.binary .le l r) s) w n)
      (plain : c.wantAtRec c.unit s = none)
      (order : PairOrder i b l r p q a) (pos : PairPosition i b l r true u l hint)
      (left : (Check.exprAt i l hint).run u = .ok (v,z))
      (read : c.tyAt l.sp = .ok (.set t)) :
      VisitPath rs c.deeper true i u l hint (n-3)
  | probe {c : Cx} {i b l r s w n j a t u hint}
      (parent : VisitPath rs c true (i+4) b (.mk (.binary .in_ l r) s) w n)
      (plain : c.wantAtRec c.unit s = none)
      (order : MemberOrder i b l r j a t u hint) :
      VisitPath rs c true j a l t (n-3)
  | container {c : Cx} {i b l r s w n j a t u hint}
      (parent : VisitPath rs c true (i+4) b (.mk (.binary .in_ l r) s) w n)
      (plain : c.wantAtRec c.unit s = none)
      (order : MemberOrder i b l r j a t u hint)
      (interval : ∀ lo hi incl, r.k ≠ .range lo hi incl)
      (list : bvAt c l.sp ≠ none → ∀ x xs, r.k ≠ .set (x::xs)) :
      VisitPath rs c true i u r hint (if (bvAt c l.sp).isSome then n-3 else n-2)
  | memberBound {c : Cx} {i b l lo hi incl sp s w n j a t u hint x z}
      (parent : VisitPath rs c true (i+3+4) b
        (.mk (.binary .in_ l (.mk (.range lo hi incl) sp)) s) w n)
      (plain : c.wantAtRec c.unit s = none)
      (order : MemberOrder (i+3) b l (.mk (.range lo hi incl) sp) j a t u hint)
      (pos : (x = lo ∧ z = u) ∨
        (x = hi ∧ ∃ v, (Check.exprAt i lo (some .int)).run u = .ok (v,z))) :
      VisitPath rs c true i z x (some .int) (n-3)
  | typedPrefix {c : Cx} {actual i b w n op l r s v a}
      (parent : VisitPath rs c actual (i+5) b (.mk (.binary op l r) s) w n)
      (kind : TypedOp op) (plain : c.wantAtRec c.unit s = none)
      (prev : TypedOp.Spine op i w b l v a) :
      VisitPath rs c false (i+5) b l w (equalityFuel c l r n true)
  | typedLeft {c : Cx} {actual i b w n op l r s}
      (parent : VisitPath rs c actual (i+5) b (.mk (.binary op l r) s) w n)
      (kind : TypedOp op) (plain : c.wantAtRec c.unit s = none)
      (keep : (w.map Check.isSetOrSeq).getD false = true) (atomic : sameLeft op l ≠ true) :
      VisitPath rs c true i b l (w.map (Check.operandTy op)) (equalityFuel c l r n true)
  | typedRight {c : Cx} {actual i b w n op l r s v a}
      (parent : VisitPath rs c actual (i+5) b (.mk (.binary op l r) s) w n)
      (kind : TypedOp op) (plain : c.wantAtRec c.unit s = none)
      (keep : (w.map Check.isSetOrSeq).getD false = true)
      (prev : (sameLeft op l ≠ true ∧
        (Check.exprAt i l (w.map (Check.operandTy op))).run b = .ok (v,a)) ∨
        TypedOp.Spine op i w b l v a) :
      VisitPath rs c true i a r (some (Check.operandTy op v.ty)) (n-3)
  | typedOrder {c : Cx} {actual i b w n op l r s p q a u e t left}
      (parent : VisitPath rs c actual (i+6) b (.mk (.binary op l r) s) w n)
      (kind : TypedOp op) (plain : c.wantAtRec c.unit s = none)
      (infer : (w.map Check.isSetOrSeq).getD false ≠ true) (atomic : sameLeft op l ≠ true)
      (checked : PairOrder i b l r p q a) (pos : PairPosition i b l r left u e t) :
      VisitPath rs c true i u e t (equalityFuel c l r n left)
  | typedSibling {c : Cx} {actual i j b w n op l r s v a}
      (parent : VisitPath rs c actual (i+5) b (.mk (.binary op l r) s) w n)
      (kind : TypedOp op) (plain : c.wantAtRec c.unit s = none)
      (prev : TypedOp.Sibling op w b l r i j v a) :
      VisitPath rs c true j a r (some (Check.siblingTy v.ty)) (n-3)
  | arithLeft {c : Cx} {actual i j b w n l r s op t p a}
      (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
      (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
      (plain : c.wantAtRec c.unit s = none) (left : ArithSpine op i t j b l p a) :
      VisitPath rs c (j == i) j b l none (n-3)
  | arithRight {c : Cx} {actual i j b w n l r s op t p a}
      (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
      (kind : Arithmetic op) (chain : actual = true → sameLeft op l = true)
      (plain : c.wantAtRec c.unit s = none) (left : ArithSpine op i t j b l p a) :
      VisitPath rs c true i a r (some t) (n-3)
  | logicLeft {c : Cx} {actual i j b w n l r s op a}
      (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
      (logical : Logical op) (plain : c.wantAtRec c.unit s = none)
      (ordinary : op = .implies → j = i) (left : Spine op i j b l a) :
      VisitPath rs c (j == i) j b l (some .bool) (n-3)
  | logicRight {c : Cx} {actual i j b w n l r s op a}
      (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
      (logical : Logical op) (plain : c.wantAtRec c.unit s = none)
      (ordinary : op = .implies → j = i) (left : Spine op i j b l a) :
      VisitPath rs c true i a r (some .bool) (n-3)

  /-- Both matchers spend a step after the scrutinee. Keep the
  selected arm's actual budget with its expected-type scan. -/
  | arm {c : Cx} {i b w n x arms s y a v z t σ original e u m hint c' j k r out τ}
      (parent : VisitPath rs c true (i+3) b (.mk (.match_ x arms) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none)
      (child : (Check.exprAt i x none).run b = .ok (y,a))
      (schedule : ArmSchedule i arms y.ty s a w v z)
      (recorded : c.checkTy x.sp = .ok t) (input : Front.lay c.st Front.layDepth t = some σ)
      (row : RowAt i arms y.ty v.ty a w original e u m hint)
      (cx : ArmContext c t σ arms original e (k+1) c')
      (scanned : SelectedArmScan j c k n e a m c')
      (checked : (Check.exprAt i e hint).run m = .ok (r,out))
      (layout : Front.lay st Front.layDepth r.ty = some τ) (visit : ¬ BVLiteral τ e) :
      VisitPath rs c' true i m e hint k
  /-- A resolved getter visits the receiver with tr directly. A stored
  projection goes through trAt and pays one more step. -/
  | getterReceiver {c : Cx} {i b w n x f s key j}
      (parent : VisitPath rs c true (i+3) b (.mk (.field x f) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none)
      (resolved : c.resAtRec c.unit f.span = some (.fn key))
      (scan : BodyLimits.Scanned j c n (.value x)) :
      VisitPath rs c true i b x none n

/-- A flattened left intermediate has index false. The translator
visits its syntax but only a true index can enter the checker IH. -/
abbrev ValuePath (rs : BodyLimits.RequestRoots st) (c : Cx) := VisitPath rs c true

theorem RootSite.covered (checked : Check.checkModel g model true = .ok st)
    (entry : Entry rs step r b c (.graph g model))
    (pos : RootSite rs r b step d u x w fuel) :
    SuffixSlot rs c d u x w ∨ ActionSlot rs c d u x w := by
  cases step with
  | false => exact .inl (pos.suffixSlot checked entry)
  | true =>
    cases pos with
    | guard body => exact .inr (.rootGuard checked entry body)
    | returned body ordinary miss => exact .inr (.rootReturn checked entry body ordinary miss)

private theorem statementDepth {xs n Γ}
    (path : BodyStmt.StmtPath rs x step d b xs n Γ c) : d = checkDepth - 1 := by
  induction path with
  | root => rfl
  | suffix _ _ _ ih => exact ih

private theorem slotDepth {sp i kind n m t}
    (pos : Slot c sp i b kind w n d u x t m) : d + 3 ≤ i := by
  cases pos <;> omega

set_option maxHeartbeats 1000000 in
/-- Statement heads and tails occupy the two outermost checker depths.
A flattened prefix may keep the parent depth, but is not a value check. -/
theorem VisitPath.location {actual}
    (path : VisitPath rs c actual d b x w fuel) :
    d < checkDepth ∧ (actual = true →
      (Boundary rs c d b x w ∧ (SuffixSlot rs c d b x w ∨ ActionSlot rs c d b x w)) ∨ d + 3 < checkDepth) := by
  have positive : 0 < checkDepth := by decide
  induction path with
  | root checked entry pos =>
    refine ⟨?_,fun _ => .inl ⟨pos.boundary checked entry,pos.covered checked entry⟩⟩
    cases pos <;> decide
  | predicate site =>
    exact ⟨by have := statementDepth site.path; omega,fun _ => .inl ⟨.predicate site.path,.inl (.predicate site)⟩⟩
  | guardLet site =>
    exact ⟨by have := statementDepth site.path; omega,fun _ => .inl ⟨.matching site.path,.inl (.guardLet site)⟩⟩
  | guard site =>
    exact ⟨by have := statementDepth site.path; omega,fun _ =>
      .inl ⟨.action (.guard site.path),.inr (.guard site.path)⟩⟩
  | returned site ordinary miss =>
    exact ⟨by have := statementDepth site.path; omega,fun _ =>
      .inl ⟨.action (.returned site.path ordinary miss),.inr (.returned site.path ordinary miss)⟩⟩
  | typedPrefix _ _ _ _ ih => exact ⟨ih.1,nofun⟩
  | argument _ _ pos _ _ _ ih =>
    have := slotDepth pos
    exact ⟨by omega,fun _ => .inr (by omega)⟩
  | heldField _ _ pos _ ih _ =>
    have := slotDepth pos
    exact ⟨by omega,fun _ => .inr (by omega)⟩
  | probe _ _ order ih =>
    cases order <;> exact ⟨by omega,fun _ => .inr (by omega)⟩
  | typedSibling _ _ _ prev ih =>
    cases prev <;> exact ⟨by omega,fun _ => .inr (by omega)⟩
  | arithLeft _ _ _ _ left ih =>
    cases left
    · exact ⟨by omega,fun _ => .inr (by omega)⟩
    · exact ⟨ih.1,by simp⟩
  | logicLeft _ _ _ _ left ih =>
    cases left
    · exact ⟨by omega,fun _ => .inr (by omega)⟩
    · exact ⟨ih.1,by simp⟩
  | _ => exact ⟨by omega,fun _ => .inr (by omega)⟩

theorem VisitPath.depth {actual}
    (path : VisitPath rs c actual d b x w fuel) :
    d < checkDepth ∧ (actual = true →
      SuffixSlot rs c d b x w ∨ ActionSlot rs c d b x w ∨ d + 3 < checkDepth) := by
  refine ⟨path.location.1,fun actual => ?_⟩
  rcases path.location.2 actual with ⟨_,slot | action⟩ | nested
  · exact .inl slot
  · exact .inr (.inl action)
  · exact .inr (.inr nested)

section
variable {s a : St} {v y : V}

/-- The checker uses the ordinary wrapper for an inferred operand. A
left-first sibling instead goes straight from recording to pairCheckedV.
The sibling indices are its value and state immediately after recording.
The enclosing comparison or typed chain fixes both the left input to the join and the
actual pairCheckedV call, including its output state. -/
inductive Finish (rs : BodyLimits.RequestRoots st) (c : Cx) (fuel d : Nat) (s : St) (x : SExpr) :
    Option Check.Ty → V → St → V → St → Prop where
  | full {w : Option Check.Ty} {v y : V} {a z : St}
      (trace : Trace d s x w v a y z) : Finish rs c fuel d s x w v a y z
  | sibling {l v p q : V} {a u z start : St} {n op e sp want}
      (parent : ValuePath rs c (d+2+6) start (.mk (.binary op e x) sp) want n)
      (kind : ComparisonOp op) (plain : c.wantAtRec c.unit sp = none)
      (order : LeftFirst start e x) (lhs : (Check.exprAt (d+2) e none).run start = .ok (l,s))
      (paid : fuel = n-3)
      (body : (Check.exprBodyAt d x (some (Check.siblingTy l.ty))).run s = .ok (v,a))
      (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy l.ty))).run s = .ok (v,u))
      (join : (Check.pairCheckedV l v x.sp).run u = .ok ((p,q),z)) :
      Finish rs c fuel d s x (some (Check.siblingTy l.ty)) v a v u
  | typed {l v p q : V} {a u z start : St} {actual i n op e sp want}
      (parent : VisitPath rs c actual (i+5) start (.mk (.binary op e x) sp) want n)
      (kind : TypedOp op) (plain : c.wantAtRec c.unit sp = none)
      (prev : TypedOp.Sibling op want start e x i (d+2) l s) (paid : fuel = n-3)
      (body : (Check.exprBodyAt d x (some (Check.siblingTy l.ty))).run s = .ok (v,a))
      (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy l.ty))).run s = .ok (v,u))
      (join : (Check.pairCheckedV l v x.sp).run u = .ok ((p,q),z)) :
      Finish rs c fuel d s x (some (Check.siblingTy l.ty)) v a v u
  /-- A fixed-width element is probed with Int but skips expectedV.
  It determines the width for the untyped literals on the right. -/
  | probe {v y : V} {a u z : St} {n r sp want}
      (parent : ValuePath rs c (d+1+4) s (.mk (.binary .in_ x r) sp) want n)
      (plain : c.wantAtRec c.unit sp = none) (paid : fuel = n-3)
      (literal : Check.literalSet r = true)
      (body : (Check.exprBodyAt d x (some .int)).run s = .ok (v,a))
      (inner : (Check.exprInnerAt (d+1) x (some .int)).run s = .ok (v,u))
      (width : Check.isBv v.ty = true)
      (rhs : (Check.exprAt (d+1) r (some (.set v.ty))).run u = .ok (y,z)) :
      Finish rs c fuel d s x (some .int) v a v u

theorem Finish.body {u} (h : Finish rs c fuel d s x w v a y u) :
    (Check.exprBodyAt d x w).run s = .ok (v,a) := by
  cases h with
  | probe _ _ _ _ body _ _ _ => exact body
  | full trace => exact trace.body
  | sibling _ _ _ _ _ _ body _ _ | typed _ _ _ _ _ body _ _ => exact body

theorem Finish.inner {u} (h : Finish rs c fuel d s x w v a y u) :
    ∃ b, (Check.exprInnerAt (d+1) x w).run s = .ok (v,b) := by
  cases h with
  | probe _ _ _ _ _ inner _ _ => exact ⟨_,inner⟩
  | full trace =>
    obtain ⟨b,inner,_⟩ := trace.continuation
    exact ⟨b,inner⟩
  | sibling _ _ _ _ _ _ _ inner _ | typed _ _ _ _ _ _ inner _ => exact ⟨_,inner⟩

theorem Finish.layout {u} (h : Finish rs c fuel d s x w v a y u) : LayoutEq y.ty v.ty := by
  intro st n
  cases h with
  | sibling | typed | probe => rfl
  | full trace =>
    cases w with
    | none => rw [trace.resultEq]
    | some t => exact trace.expectedLayout.trans (compatibleLayout (trace.accepts t rfl)).symm

end

/-- A checked collection slot includes direct literal arguments. Only
slots that need a value translation become recursive value paths. -/
def SlotPath (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (a : St) (x : SExpr) (t : Option Check.Ty) (m : Nat) : Prop :=
  ∃ i b kind sp w n, ValuePath rs c i b (.mk kind sp) w (n+1) ∧
    c.wantAtRec c.unit sp = none ∧ Slot c sp i b kind w n d a x t m

/-- For a flattened left branch the path carries the remaining fuel
but does not provide a ValuePath for a recursive call. -/
theorem flattenedLeft {actual i n op l r s a}
    (parent : VisitPath rs c actual (i+4) b (.mk (.binary op l r) s) w n)
    (logical : Logical op) (flat : op ≠ .implies) (plain : c.wantAtRec c.unit s = none)
    (left : Spine op i (i+4) b l a) :
    VisitPath rs c false (i+4) b l (some .bool) (n-3) := by
  have p := VisitPath.logicLeft parent logical plain (fun h => False.elim (flat h)) left
  rw [show ((i+4) == i) = false from beq_eq_false_iff_ne.mpr (by omega)] at p
  exact p

private theorem sameFlatOp {op other : BinaryOp} (kind : Arithmetic op ∨ op = .and ∨ op = .or)
    (eq : (other == op) = true) : other = op := by
  rcases kind with arith | rfl | rfl
  · cases arith <;> cases other <;> first | rfl | contradiction
  all_goals cases other <;> first | rfl | contradiction

/-- Both loops skip left branches without changing the input state.
Follow these links up to the first actual check of the same operator. -/
theorem VisitPath.flatParent {actual i e}
    (path : VisitPath rs c actual i b e w fuel) (skip : actual = false)
    {op : BinaryOp} {target : SExpr} (kind : Arithmetic op ∨ op = .and ∨ op = .or)
    (pos : ArithPrefix op target e) :
    ∃ j l r sp hint n, i = j+4 ∧ ValuePath rs c (j+4) b (.mk (.binary op l r) sp) hint n ∧
      ArithPrefix op target l := by
  induction path generalizing op target <;> try contradiction
  case typedPrefix =>
    rename_i typed _ prev _
    have disjoint {o} (t : TypedOp o) (flat : Arithmetic o ∨ o = .and ∨ o = .or) : False := by
      rcases flat with a | rfl | rfl
      · cases t <;> cases a
      all_goals cases t
    have same := pos.same
    cases prev <;> simp [sameLeft,Expr.k] at same <;>
      cases sameFlatOp kind same <;> exact (disjoint typed kind).elim
  case arithLeft actual _ _ _ _ _ _ _ _ _ _ _ _ parent _ _ _ left ih
     | logicLeft actual _ _ _ _ _ _ _ _ _ _ parent _ _ _ left ih =>
    cases left with
    | leaf => simp at skip
    | branch =>
      have same := pos.same
      simp [sameLeft,Expr.k] at same
      have eq := sameFlatOp kind same
      subst op
      cases actual with
      | true => exact ⟨_,_,_,_,_,_,rfl,parent,pos⟩
      | false => exact ih rfl kind (.left pos)

/-- A skipped arithmetic prefix has the same checker input as the
actual visit at the head of its flattened chain. -/
theorem VisitPath.arithmeticParent {actual i e}
    (path : VisitPath rs c actual i b e w fuel) (skip : actual = false)
    {op : BinaryOp} {target : SExpr} (kind : Arithmetic op) (pos : ArithPrefix op target e) :
    ∃ j l r sp hint n, ValuePath rs c (j+4) b (.mk (.binary op l r) sp) hint n ∧
      ArithPrefix op target l := by
  obtain ⟨_,_,_,_,_,_,_,parent,inside⟩ := path.flatParent skip (.inl kind) pos
  exact ⟨_,_,_,_,_,_,parent,inside⟩

/-- A skipped and/or prefix belongs to the left subtree of a checked
parent in the same context and with the same checker input. -/
theorem VisitPath.booleanParent {actual i e}
    (path : VisitPath rs c actual i b e w fuel) (skip : actual = false)
    {op : BinaryOp} {target : SExpr} (flat : op = .and ∨ op = .or)
    (pos : ArithPrefix op target e) :
    ∃ j l r sp hint n, ValuePath rs c (j+4) b (.mk (.binary op l r) sp) hint n ∧
      ArithPrefix op target l := by
  obtain ⟨_,_,_,_,_,_,_,parent,inside⟩ := path.flatParent skip (.inr flat) pos
  exact ⟨_,_,_,_,_,_,parent,inside⟩

private theorem sameTypedOp {op other : BinaryOp} (kind : TypedOp op)
    (eq : (other == op) = true) : other = op := by
  cases kind <;> cases other <;> first | rfl | contradiction

/-- A skipped typed fold has no independent expression check. Its
first actual ancestor has the same input state and expectation, and
the same operator all the way down to the target. -/
theorem VisitPath.typedAncestor {actual i e}
    (path : VisitPath rs c actual i b e w fuel) (skip : actual = false)
    {op : BinaryOp} {target : SExpr} (kind : TypedOp op) (pos : ArithPrefix op target e) :
    ∃ j l r sp n, i = j+5 ∧ ValuePath rs c (j+5) b (.mk (.binary op l r) sp) w n ∧
      ArithPrefix op target l := by
  induction path generalizing op target <;> try contradiction
  case typedPrefix actual _ _ _ _ other _ _ _ _ _ parent _ _ prev ih =>
    have same := pos.same
    have eq : other = op := by
      cases prev <;> simp [sameLeft,Expr.k] at same <;> exact sameTypedOp kind same
    subst op
    cases actual with
    | true => exact ⟨_,_,_,_,_,rfl,parent,pos⟩
    | false => exact ih rfl kind (.left pos)
  case arithLeft _ arith _ _ left _ =>
    cases left with
    | leaf => simp at skip
    | branch =>
      have same := pos.same
      simp [sameLeft,Expr.k] at same
      cases sameTypedOp kind same
      cases kind <;> cases arith
  case logicLeft _ logical _ _ left _ =>
    cases left with
    | leaf => simp at skip
    | branch =>
      have same := pos.same
      simp [sameLeft,Expr.k] at same
      cases sameTypedOp kind same
      cases kind <;> simp [Logical] at logical

theorem VisitPath.typedParent {actual i e}
    (path : VisitPath rs c actual i b e w fuel) (skip : actual = false)
    {op : BinaryOp} {target : SExpr} (kind : TypedOp op) (pos : ArithPrefix op target e) :
    ∃ j l r sp n, ValuePath rs c (j+5) b (.mk (.binary op l r) sp) w n ∧
      ArithPrefix op target l := by
  obtain ⟨_,_,_,_,_,_,parent,inside⟩ := path.typedAncestor skip kind pos
  exact ⟨_,_,_,_,_,parent,inside⟩

/-- A skipped arithmetic position comes from the accumulator at
that precise subtree, with its own checker input and output states. -/
theorem VisitPath.skippedArithmetic {cx : Cx} {op i l r sp want n}
    (path : VisitPath rs cx false i b (.mk (.binary op l r) sp) want n)
    (kind : Arithmetic op) :
    ∃ d t v z, ArithSpine op d t i b (.mk (.binary op l r) sp) v z := by
  generalize eq : false = actual at path
  cases path <;> try contradiction
  case typedPrefix =>
    have disjoint {o} (t : TypedOp o) (a : Arithmetic o) : False := by
      cases t <;> cases a
    rename_i prev _
    cases prev <;> exact (disjoint (by assumption) kind).elim
  case arithLeft =>
    rename_i left
    cases left with
    | leaf => simp at eq
    | branch prev right ty combine => exact ⟨_,_,_,_,.branch prev right ty combine⟩
  case logicLeft =>
    rename_i logical _ _ _ left
    cases left
    · simp at eq
    · cases kind <;> simp [Logical] at logical

/-- The local projection of #440 Reached and At. Trace is recovered
from the checker. Frame describes the corresponding target bindings. -/
structure ExprReached (rs : BodyLimits.RequestRoots st) (d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) (raw : V) (mid : St) (result : V) (out : St)
    (fuel : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty) : Prop
    extends Trace d b x w raw mid result out, Frame st b Γ c where
  selected : BodyLimits.roots st = .ok rs
  scan : BodyLimits.scan st = .ok ()
  path : ValuePath rs c (d+2) b x w fuel
  functions : Φ = FnTyEnv.empty
  site : BodyLimits.site c x.sp = .ok ()
  layout : Front.lay st Front.layDepth result.ty = some τ

/-- The selected-root projection of checkedExpressions. Neither the
expression result nor its checker run, receiver or scope is assumed.
The site and result layout are the target side of the induction. -/
theorem checkedReached (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ()) :
    ∀ {step r c Γ}, Requested rs step r c → BodyStmt.StateBinding rs r c Γ →
      ∃ b, Entry rs step r b c (.graph g model) ∧ Frame st b Γ c ∧
        ∀ {d u x w fuel}, RootSite rs r b step d u x w fuel →
        ∃ i raw mid v a, d = i+2 ∧ Trace i u x w raw mid v a ∧
          (∀ τ, BodyLimits.site c x.sp = .ok () →
            Front.lay st Front.layDepth v.ty = some τ →
            ExprReached rs i u x w raw mid v a fuel FnTyEnv.empty Γ c τ) := by
  obtain ⟨h⟩ := BodyHistory.checkedHistory hc
  intro step r c Γ request binding
  obtain ⟨b,entry,_,scope⟩ := BodyStmt.selectedEntries hc selected request
  have frame := entryFrame h selected entry (scope Γ binding)
  refine ⟨b,entry,frame,?_⟩
  intro d u x w fuel pos
  obtain ⟨v,a,i,raw,mid,rfl,trace⟩ := rootTrace entry pos
  refine ⟨i,raw,mid,v,a,rfl,trace,?_⟩
  intro τ site result
  refine ⟨trace,?_,selected,scan,.root hc entry pos,rfl,site,result⟩
  generalize i + 2 = n at pos
  cases pos with
  | returned _ _ miss => exact frame.transport (probePreserves miss)
  | predicate | guard | firstLet => exact frame

/-- The ordered matcher allocates ms, distinct from the l and p slots
used by statement guards. No live source lookup may refer to this slot. -/
structure MatchScope (c : Cx) : Prop where
  active : c.active = [c.key]
  separate : BodyStmt.Separate c
  spare : BodyStmt.Spare c
  self : c.self ≠ some (c.temp "ms")
  locals : ∀ x, (x,c.temp "ms") ∉ c.locals
  flat : ∀ role ∈ ["m","ignore","p"], generated role ∉ c.live

def EntrySpace (c : Cx) : Prop := c.temp "entry" ∉ c.live

theorem Frame.temporary {role : String} {σ : Ty} (frame : Frame st b Γ c)
    (space : c.temp role ∉ c.live) :
    Frame st b (Γ.extend (c.temp role) σ) c.deeper := by
  have keep {y} (live : y ∈ c.live) : (Γ.extend (c.temp role) σ) y = Γ y := by
    have ne : y ≠ c.temp role := fun h => space (h ▸ live)
    simp [TyEnv.extend,ne]
  refine ⟨⟨?_,?_⟩,frame.finalState,frame.unit,frame.owner,frame.recording,frame.ordinary⟩
  · intro has
    obtain ⟨x,t,self,lay,get⟩ := frame.scope.receiver has
    exact ⟨x,t,self,lay,(keep (by simp [Cx.live,self])).trans get⟩
  · intro name ty o seen
    obtain ⟨x,t,hit,lay,get⟩ := frame.scope.visible name ty o seen
    refine ⟨x,t,hit,lay,(keep ?_).trans get⟩
    rcases hit with localHit | ⟨_,_,self⟩
    · obtain ⟨a,u,eq,_⟩ := List.lookup_eq_some_iff.mp localHit
      simp [Cx.live,eq]
    · simp [Cx.live,self]

theorem msProtected (c : Cx) : BodyStmt.Guard.Protected c.deeper (c.temp "ms") := by
  refine ⟨fun x => Cx.temp_ne_name _ _ _ x,?_⟩
  intro i _ eq
  have first := congrArg (fun v : String => v.toList[1]?) eq
  simp only [Cx.temp,BodyStmt.slot,generated,String.toList_append] at first
  cases first

theorem Frame.entered (frame : Frame st b Γ c) (enter : Check.enter.run b = .ok ((),u)) :
    Frame st u Γ c := by
  cases enter
  exact ⟨⟨frame.scope.receiver,frame.scope.visible⟩,frame.finalState,frame.unit,frame.owner,
    frame.recording,frame.ordinary⟩

theorem Frame.matchScope {σ : Ty} (frame : Frame st b Γ c) (fresh : MatchScope c) :
    BodyStmt.Frame b (Γ.extend (c.temp "ms") σ) c.deeper := by
  have keep {x : Var} (live : c.self = some x ∨ ∃ name, (name,x) ∈ c.locals) :
      (Γ.extend (c.temp "ms") σ) x = Γ x := by
    have ne : x ≠ c.temp "ms" := by
      rintro rfl
      rcases live with self | ⟨name,mem⟩
      · exact fresh.self self
      · exact fresh.locals name mem
    simp [TyEnv.extend,ne]
  refine ⟨frame.unit,frame.owner,fresh.active,frame.recording,?_,?_⟩
  · intro has
    obtain ⟨x,t,self,lay,get⟩ := frame.scope.receiver has
    exact ⟨x,t,self,lay,(keep (.inl self)).trans get⟩
  · intro name t o seen
    obtain ⟨x,σ,hit,lay,get⟩ := frame.scope.visible name t o seen
    refine ⟨x,σ,hit,lay,(keep ?_).trans get⟩
    rcases hit with localHit | ⟨_,_,self⟩
    · obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp localHit
      exact .inr ⟨name,by simp [eq]⟩
    · exact .inl self

/-- Only the visible name and type matter across alternatives.
The list order and the checker metadata of each binding may differ. -/
structure Exports (a u : St) : Prop where
  unit : u.cur = a.cur
  owner : u.within = a.within
  record : u.record = a.record
  receiver : u.body.hasSelf = a.body.hasSelf
  selfTy : u.body.selfTy = a.body.selfTy
  names : ∀ x ty info, (u.body.scopes.findSome? fun sc => sc.lookup x) = some (ty,info) →
    ∃ o, (a.body.scopes.findSome? fun sc => sc.lookup x) = some (ty,o)

theorem Exports.frame (h : Exports b u) (frame : BodyStmt.Frame b Γ c) :
    BodyStmt.Frame u Γ c := by
  refine ⟨h.unit.trans frame.unit,h.owner.trans frame.owner,frame.active,
    h.record.trans frame.recording,?_,?_⟩
  · rw [h.receiver,h.selfTy]; exact frame.scope.receiver
  · intro x t o seen
    obtain ⟨_,old⟩ := h.names x t o seen
    exact frame.scope.visible _ _ _ old

/-- Checker history still needed at a match. Direct patterns use their
actual run. Only an expanded alternative needs a separate check with
the same incoming scope and the first alternative's visible exports. -/
structure ArmHistory (c : Cx) (d : Nat) (arms : List Arm) (input target : Check.Ty)
    (b : St) (w : Option Check.Ty) : Prop where
  lookups : ∀ {p e a u hint}, RowAt d arms input target b w p e a u hint →
    BodyStmt.Guard.Lookups c d a p input
  alternatives : ∀ {ps sp e a u hint q},
    RowAt d arms input target b w (.mk (.or ps) sp) e a u hint →
    Alternative (.mk (.or ps) sp) q → (∀ xs s, q ≠ Pattern.mk (.or xs) s) →
    ∃ j s pat m, Preserves a s ∧ (Check.patternAt j q input none).run s = .ok (pat,m) ∧
      BodyStmt.Guard.Lookups c j s q input ∧ Exports m u

theorem Alternative.root {p q} (h : Alternative p q) :
    p = q ∨ ∃ ps sp, p = Pattern.mk (.or ps) sp := by
  induction h with
  | same => exact .inl rfl
  | pick _ _ ih =>
    rcases ih with rfl | expanded
    · exact .inr ⟨_,_,rfl⟩
    · exact .inr expanded

variable {arms : List Arm} {input target t : Check.Ty} {p q : Pattern} {a : St}
  {hint : Option Check.Ty} {Φ : FnTyEnv} {σ : Ty}

/-- Earlier rows can change recordings, but each completed arm closes its scope. -/
theorem Prefix.restore {pre s} (seen : Prefix d arms input b pre w s hint) :
    Preserves b s := by
  induction seen with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons enter pattern body leave _ ih =>
    obtain ⟨lex,unit,owner,record,mode⟩ := armPreserves enter pattern body leave
    obtain ⟨same,unit',owner',record',mode'⟩ := ih
    exact ⟨same.trans lex,unit'.trans unit,owner'.trans owner,record'.trans record,mode'.trans mode⟩

theorem RowAt.mode {e} (row : RowAt d arms input target b w p e a u hint) :
    u.staticOnly = a.staticOnly := by
  obtain ⟨_,run⟩ := row.pattern
  exact (((BodyHistory.Pass.step d).patternAt p input none).run (b := true) run).staticOnly

theorem ArmHistory.replay {p e hint q} (h : ArmHistory c d arms input target b w)
    (row : RowAt d arms input target b w p e a u hint)
    (choice : Alternative p q) (single : ∀ ps sp, q ≠ Pattern.mk (.or ps) sp) :
    ∃ j s pat m, Preserves a s ∧ (Check.patternAt j q input none).run s = .ok (pat,m) ∧
      BodyStmt.Guard.Lookups c j s q input ∧ Exports m u := by
  rcases choice.root with rfl | ⟨ps,sp,rfl⟩
  · obtain ⟨pat,test⟩ := row.pattern
    exact ⟨d,a,pat,u,⟨rfl,rfl,rfl,rfl,rfl⟩,test,h.lookups row,
      ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ hit => ⟨_,hit⟩⟩⟩
  · exact h.alternatives row choice single

theorem ArmHistory.prepare (h : ArmHistory c d arms input target b w)
    (fresh : MatchScope c) (frame : Frame st b Γ c) (row : RowAt d arms input target b w p x a u hint)
    (choice : Alternative p q) (single : ∀ ps sp, q ≠ Pattern.mk (.or ps) sp)
    (origin : t = input ∨ (Check.narrowsToNat input .nat = true ∧ t = .nat))
    (layout : Front.lay c.st Front.layDepth input = some σ)
    (scan : BodyLimits.pattern c false fuel t q = .ok ()) :
    ∃ r : PRes Φ, matchPat .testing fuel c.deeper q t σ (fun _ => varAt (c.temp "ms") σ) = .ok r ∧
      (∃ test, r.cond (Γ.extend (c.temp "ms") σ) = .ok test) ∧
      BodyStmt.Ready r.lets (Γ.extend (c.temp "ms") σ) ∧
      Frame st u (BodyStmt.letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx := by
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  have start := (frame.transport pre.restore).entered entered
  obtain ⟨j,s,pat,m,same,test,look,exported⟩ := h.replay row choice single
  let v : Open Φ σ := fun _ => varAt (c.temp "ms") σ
  rw [(narrowPattern (σ := σ) (v := v) (c := c) (p := q) (n := fuel) origin).2] at scan
  obtain ⟨r,hit,ok⟩ := BodyStmt.Guard.checked c j test look (c := c.deeper) (v := v)
    rfl rfl layout (msProtected c) BodyStmt.Guard.variableRead scan
  have read : Γ.extend (c.temp "ms") σ (c.temp "ms") = some σ := by simp [TyEnv.extend]
  obtain ⟨post,_⟩ := ok.post ((start.transport same).matchScope (σ := σ) fresh)
    fresh.separate fresh.spare.deeper
  have out := exported.frame post
  refine ⟨r,?_,ok.test read,ok.ready read,out.scope,ok.state.trans frame.finalState,
    out.unit,out.owner,out.recording,row.mode.trans start.ordinary⟩
  exact (narrowPattern (v := v) (c := c.deeper) (p := q) (n := fuel) origin).1.trans hit

/-- The positions selected by a flat pattern are checked field indices.
The induced writes describe the locals visible to its body, even if a
named pattern visits the fields in a different order. -/
inductive FieldWrites (fs : List Check.Field) : List (Nat × String) → St → St → Prop where
  | nil {s} : FieldWrites fs [] s s
  | cons {i name f s z binds} (hit : fs[i]? = some f)
      (tail : FieldWrites fs binds (BodyBindings.push s ⟨.source name,f.ty,.none⟩) z) :
      FieldWrites fs ((i,name)::binds) s z

/-- Agreement of the flat constructor probe with the checker's source
bindings. No target context or translation of the body occurs here. -/
def FlatHistory (c : Cx) (d : Nat) (arms : List Arm) (input target : Check.Ty)
    (b : St) (w : Option Check.Ty) (t : Check.Ty) (k : Nat) : Prop :=
  ∀ {cs ctor binds e}, c.ctorInfo t = .ok cs → flatNames c t arms = true → ctor ∈ cs →
    ctorArm ctor.1 (ctor.2.map c.patternField) k arms = .ok (binds,e) →
    ∃ p a u hint z, RowAt d arms input target b w p e a u hint ∧
      FieldWrites ctor.2 binds a z ∧ Exports z u

theorem ChainEnv.keep {Δ : TyEnv} (env : ChainEnv Γ Δ) (fresh : MatchScope c)
    (role : String) (kind : role = "ignore" ∨ role = "p") (ty : Ty) :
    BodyStmt.Preserves c Γ (Δ.extend (generated role) ty) := by
  intro x live
  have ne : ∀ r ∈ ["m","ignore","p"], x ≠ generated r :=
    fun r mem eq => fresh.flat r mem (eq ▸ live)
  have same : Δ x = Γ x := by
    induction env with
    | root => rfl
    | next _ ih => rw [TyEnv.extend,ite_eq_right (ne "m" (by simp)),ih]
  rw [TyEnv.extend,ite_eq_right (ne role (by rcases kind with rfl | rfl <;> simp)),same]

theorem Frame.held {Δ : TyEnv} (frame : Frame st b Γ c) (fresh : MatchScope c)
    (ext : BodyStmt.Preserves c Γ Δ) : BodyStmt.Frame b Δ c := by
  refine ⟨frame.unit,frame.owner,fresh.active,frame.recording,?_,?_⟩
  · intro has
    obtain ⟨x,ty,self,layout,bound⟩ := frame.scope.receiver has
    exact ⟨x,ty,self,layout,(ext x (by simp [Cx.live,self])).trans bound⟩
  · intro x ty info seen
    obtain ⟨y,t,hit,layout,bound⟩ := frame.scope.visible x ty info seen
    refine ⟨y,t,hit,layout,(ext y ?_).trans bound⟩
    rcases hit with read | ⟨_,_,self⟩
    · obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp read
      simp [Cx.live,eq]
    · simp [Cx.live,self]

private theorem fieldLayoutAt {fs : List Check.Field} {ts : List Ty} {i : Nat} {f}
    (fields : fs.mapM (c.lay ·.ty) = .ok ts) (hit : fs[i]? = some f) :
    ∃ ty, ts[i]? = some ty ∧ Front.lay c.st Front.layDepth f.ty = some ty := by
  induction fs generalizing i ts with
  | nil => simp at hit
  | cons g fs ih =>
    rw [List.mapM_cons] at fields
    cases hd : c.lay g.ty with
    | error => rw [hd] at fields; contradiction
    | ok t =>
      rw [hd] at fields
      cases tl : fs.mapM (c.lay ·.ty) with
      | error => rw [tl] at fields; contradiction
      | ok us =>
        rw [tl] at fields
        cases fields
        cases i with
        | zero =>
          cases hit
          refine ⟨t,rfl,?_⟩
          unfold Cx.lay at hd
          split at hd <;> cases hd
          assumption
        | succ i => exact ih (i := i) (ts := us) tl hit

theorem FieldWrites.install {fs : List Check.Field} {ts : List Ty} {binds} {role : String}
    (writes : FieldWrites fs binds a u) (fields : fs.mapM (c.lay ·.ty) = .ok ts)
    (frame : BodyStmt.Frame a Γ c) (sep : BodyStmt.Separate c)
    (read : Γ (generated role) = some (Front.tupTy ts)) :
    let pair := fieldLets (Φ := Φ) c ts (generated role) binds
    BodyStmt.Ready pair.1 Γ ∧ BodyStmt.Frame u (BodyStmt.letEnv pair.1 Γ) pair.2 ∧
      pair.2.st = c.st := by
  induction writes generalizing Γ c with
  | nil => exact ⟨True.intro,frame,rfl⟩
  | @cons i name f s z binds hit tail ih =>
    obtain ⟨ty,index,layout⟩ := fieldLayoutAt fields hit
    have eq : ts.getD i .bool = ty := by rw [List.getD_eq_getElem?_getD,index]; rfl
    have keep : (Γ.extend (c.name name) ty) (generated role) = some (Front.tupTy ts) := by
      rw [TyEnv.extend,Cx.name,ite_eq_right (generated_ne_source role "" c.fn name),read]
    have next := frame.installName (name := name) (o := .none) sep (fun _ _ => rfl) rfl layout
    have rest := ih (c := c.bind name) fields next (sep.bind name) keep
    have projection := BodyStmt.Guard.Reads.field (BodyStmt.Guard.variableRead (Φ := Φ)) index read
    subst ty
    exact ⟨⟨projection,rest.1⟩,rest.2⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
