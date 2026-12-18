import Pipeline.Surface.Tr.Whole.Records.BodyRecordPathScope
import Pipeline.Surface.Tr.Families.Records

/-! F0019, #440. Retain the checker state at each written field.
Shorthand fields use a path query without an enclosing expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St M V)
open Families.Records (Entries)
open BodyHistory (bindRun)

/-- A successful `valueOf` call. For shorthand the path and the span
both come from the field identifier, even under an expected type. -/
inductive FieldCheck (d : Nat) (b : St) (x : Ident) (ty : Check.Ty) :
    Option SExpr → St → Prop where
  | explicit {e v m} (expr : (Check.exprAt d e (some ty)).run b = .ok (v,m)) :
      FieldCheck d b x ty (some e) m
  | shorthand {v m}
      (path : (Check.pathExprAt d ⟨[x],x.span⟩ (some ty)).run b = .ok (v,m))
      (accepted : Check.compatible v.ty ty = true) : FieldCheck d b x ty none m

/-- Unlike declaration order, the source order determines the state
used by the next explicit value, shorthand, or spread expression. -/
inductive RowChecks (d : Nat) (fields : List Check.Field) :
    St → Entries → St → Prop where
  | nil {b} : RowChecks d fields b [] b
  | cons {b x rhs f m rest z}
      (decl : fields.find? (·.name == x.text) = some f)
      (checked : FieldCheck d b x f.ty rhs m)
      (later : RowChecks d fields m rest z) :
      RowChecks d fields b ((x,rhs)::rest) z

section
variable {d : Nat} {b m z : St} {x : Ident} {v : V}
  {fields : List Check.Field} {gs : Entries} {rhs : Option SExpr}

def FieldScopes (d : Nat) (gs : Entries) : Prop :=
  ∀ {x e}, (x,some e) ∈ gs → ∀ ty, KeepsScope (Check.exprAt d e (some ty))

theorem RowChecks.scope (rows : RowChecks d fields b gs z) (values : FieldScopes d gs) :
    z.body = b.body ∧ z.within = b.within := by
  induction rows with
  | nil => exact ⟨rfl,rfl⟩
  | cons decl checked later ih =>
    obtain ⟨body,owner⟩ := ih (fun mem => values (List.mem_cons_of_mem _ mem))
    cases checked with
    | explicit expr =>
      obtain ⟨head,within⟩ := values (.head _) _ expr
      exact ⟨body.trans head,owner.trans within⟩
    | shorthand path _ =>
      exact ⟨body.trans (pathScope path).1,owner.trans (pathScope path).2⟩

/-- Recover the check at a selected field, including the actual
earlier checks. The prefix may contain cache or recording writes. -/
theorem RowChecks.atField {pre rest : Entries}
    (rows : RowChecks d fields b (pre ++ (x,rhs)::rest) z) :
    ∃ a f m, RowChecks d fields b pre a ∧ fields.find? (·.name == x.text) = some f ∧
      FieldCheck d a x f.ty rhs m ∧ RowChecks d fields m rest z := by
  induction pre generalizing b with
  | nil =>
    cases rows with
    | cons decl checked later => exact ⟨_,_,_,.nil,decl,checked,later⟩
  | cons y ys ih =>
    cases rows with
    | cons decl checked later =>
      obtain ⟨a,f,m,first,hit,check,last⟩ := ih later
      exact ⟨a,f,m,.cons decl checked first,hit,check,last⟩

private theorem shorthandCheck {ty}
    (run : (do
      let pv ← Check.pathExprAt d ⟨[x],x.span⟩ (some ty)
      Check.expectTy pv.ty ty x.span
      return Check.coerce pv ty : M V).run b = .ok (v,m)) :
    FieldCheck d b x ty none m := by
  obtain ⟨pv,a,path,rest⟩ := bindRun run
  obtain ⟨⟨⟩,z,accept,last⟩ := bindRun rest
  cases last
  unfold Check.expectTy at accept
  split at accept
  · cases accept; exact .shorthand path (by assumption)
  · obtain ⟨_,_,_,rest⟩ := bindRun accept
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

private abbrev StepField := Ident × Option SExpr → List String → M (ForInStep (List String))

private def ChecksField (d : Nat) (fields : List Check.Field) (step : StepField) : Prop :=
  ∀ {x rhs before b result m}, (step (x,rhs) before).run b = .ok (result,m) →
    ∃ f, fields.find? (·.name == x.text) = some f ∧ x.text ∉ before ∧
      FieldCheck d b x f.ty rhs m ∧ result = .yield (x.text :: before)

private theorem rowLoop {step : StepField} {before given : List String}
    (run : (forIn gs before step).run b = .ok (given,z))
    (each : ChecksField d fields step) (unique : before.Nodup) :
    RowChecks d fields b gs z ∧ given = (gs.map (·.1.text)).reverse ++ before ∧ given.Nodup := by
  induction gs generalizing b before with
  | nil => cases run; exact ⟨.nil,rfl,unique⟩
  | cons pair gs ih =>
    obtain ⟨x,rhs⟩ := pair
    rw [List.forIn_cons] at run
    obtain ⟨next,m,head,rest⟩ := bindRun run
    obtain ⟨f,found,fresh,checked,rfl⟩ := each head
    obtain ⟨tail,names,distinct⟩ := ih rest (List.nodup_cons.mpr ⟨fresh,unique⟩)
    exact ⟨.cons found checked tail,by simp [names],distinct⟩

end

-- Both field loops share the successful branch. The struct loop also
-- queries derived fields on a miss, then rejects the entry.
local macro "checked_entry" : tactic => `(tactic|
  (intro x rhs before b result m run
   dsimp only at run
   split at run
   · rename_i f found
     split at run
     · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
     rename_i fresh
     obtain ⟨v,u,value,last⟩ := bindRun run
     cases last
     refine ⟨f,found,by simpa using fresh,?_,rfl⟩
     cases rhs with
     | some e => exact .explicit value
     | none => exact shorthandCheck value
   · obtain ⟨_,_,bad,later⟩ := bindRun run
     first | contradiction
           | split at later <;> obtain ⟨_,_,error,_⟩ := bindRun later <;> contradiction))

/-- Only explicit generic arguments can change state before the
struct lookup or the fallback constructor probe. -/
def RowStart (d : Nat) (p : _root_.Surface.Path) (args : List TypeExpr) (b a : St) :=
  a = b ∨ ∃ u n t, Check.scopedPath.go b b.cur p.segments = (u,[n]) ∧
    b.genericStructs.contains (b.units[u]!.pre ++ n.text) = true ∧
    args.isEmpty = false ∧
    (Check.instGenericAt d (b.units[u]!.pre ++ n.text) args p.span).run b = .ok (t,a)

def CompleteRow (fields : List Check.Field) (gs : Entries) :=
  ∀ f ∈ fields, f.name ∈ gs.map (·.1.text)

private theorem completeRow {fields : List Check.Field} {gs : Entries}
    (passed : ∀ f, fields.find? (fun x => !(gs.map (·.1.text)).reverse.contains x.name) =
      some f → False) : CompleteRow fields gs := by
  have none : fields.find? (fun x => !(gs.map (·.1.text)).reverse.contains x.name) = none := by
    cases h : fields.find? _ with
    | none => rfl
    | some f => exact False.elim (passed f h)
  simpa [CompleteRow] using none

inductive RowFinish (d : Nat) (id : Nat) (fields : List Check.Field) (gs : Entries) (m : St) :
    Option SExpr → St → Prop where
  | whole (complete : CompleteRow fields gs) : RowFinish d id fields gs m none m
  | update {e v z} (base : (Check.exprAt d e (some (.def_ id))).run m = .ok (v,z)) :
      RowFinish d id fields gs m (some e) z

inductive Construction (d : Nat) (b : St) (p : _root_.Surface.Path) (args : List TypeExpr)
    (gs : Entries) (w : Option Check.Ty) : Option SExpr → V → St → Prop where
  | record {a id fields m base z}
      (start : RowStart d p args b a)
      (decl : a.types[id]!.kind = .struct fields)
      (rows : RowChecks d fields a gs m)
      (finish : RowFinish d id fields gs m base z) :
      Construction d b p args gs w base {ty := .def_ id} z
  | variant {a t i u cs m z}
      (start : RowStart d p args b a)
      (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (t,i),u))
      (ctors : (Check.variantCtors t).run u = .ok (cs,u))
      (rows : RowChecks d (cs.getD [])[i]!.fields u gs m)
      (complete : CompleteRow (cs.getD [])[i]!.fields gs)
      (note : (Check.noteRes p.span (.ctor t i)).run m = .ok ((),z)) :
      Construction d b p args gs w none {ty := t} z

variable {d : Nat} {b z : St} {gs : Entries} {v : V}

private theorem variantsSame {t cs} (run : (Check.variantCtors t).run b = .ok (cs,z)) :
    z = b := by
  cases t <;> simp only [Check.variantCtors,Check.defOf,StateT.run_bind,StateT.run_get,
    StateT.run_pure,pure_bind] at run
  all_goals repeat' first | cases run | split at run
  all_goals rfl

set_option maxHeartbeats 1500000 in
/-- Invert both branches of the checker. Only a struct can return
through a spread, checked after all supplied entries. -/
theorem structChecks {p args base w sp}
    (run : (Check.structExprAt (d+1) p args gs base w sp).run b = .ok (v,z)) :
    Construction d b p args gs w base v z ∧ (gs.map (·.1.text)).Nodup := by
  rw [Check.structExprAt.eq_def] at run
  dsimp -zeta only at run
  -- Keep the checker's shared continuations instead of duplicating
  -- the field loops in every owner-resolution branch.
  extract_lets -underBinder +onlyGivenNames expr path resolve valueOf selfName go at run
  clear_value selfName
  have self : ∃ this, (go this).run b = .ok (v,z) := by
    clear_value go
    split at run
    · rw [StateT.run_bind,StateT.run_get,pure_bind] at run
      split at run
      · rw [pure_bind] at run; exact ⟨_,run⟩
      · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
    · rw [pure_bind] at run; exact ⟨_,run⟩
  clear run
  obtain ⟨this,run⟩ := self
  dsimp -zeta only [go] at run
  extract_lets -underBinder +onlyGivenNames build at run
  clear go selfName
  have named : ∃ a choice, RowStart d p args b a ∧
      (build choice).run a = .ok (v,z) := by
    clear_value build
    dsimp only at run
    split at run
    · rw [pure_bind] at run; exact ⟨_,_,.inl rfl,run⟩
    obtain ⟨_,_,loc,rest⟩ := bindRun run
    cases loc
    clear run
    simp only [pure_bind] at rest
    repeat' first
      | exact ⟨_,_,.inl rfl,rest⟩
      | rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
      | split at rest
      | obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction
    all_goals
      obtain ⟨t,y,inst,finish⟩ := bindRun rest
      have boot : RowStart d p args b y := by
        right
        rename_i u n loc generic explicit
        exact ⟨u,n,t,loc,generic,by simpa using explicit,inst⟩
      split at finish <;> exact ⟨_,_,boot,finish⟩
  clear run
  obtain ⟨a,choice,init,run⟩ := named
  dsimp -zeta only [build] at run
  extract_lets -underBinder +onlyGivenNames variant at run
  clear build
  have fallback (h : (variant ()).run a = .ok (v,z)) :
      Construction d b p args gs w base v z ∧ (gs.map (·.1.text)).Nodup := by
    dsimp only [variant,resolve] at h
    obtain ⟨_,u,ctor,rest⟩ := bindRun h
    split at rest
    · rename_i t i
      split at rest
      · obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction
      rename_i noBase
      have eq : base = none := by simpa using noBase
      subst base
      obtain ⟨cs,_,ctors,rest⟩ := bindRun rest
      cases variantsSame ctors
      obtain ⟨given,m,loop,final⟩ := bindRun rest
      obtain ⟨rows,names,unique⟩ := rowLoop (d := d) (fields := (cs.getD [])[i]!.fields)
        loop (by checked_entry) List.nodup_nil
      simp only [List.append_nil] at names
      subst given
      split at final
      · obtain ⟨_,_,bad,_⟩ := bindRun final; contradiction
      rename_i complete
      obtain ⟨⟨⟩,_,note,last⟩ := bindRun final
      cases last
      exact ⟨.variant init ctor ctors rows (completeRow complete) note, (List.reverse_perm _).nodup unique⟩
    · contradiction
  split at run
  · rename_i id name
    obtain ⟨_,_,read,tail⟩ := bindRun run
    cases read
    split at tail
    · rename_i decls decl
      dsimp only at tail
      obtain ⟨given,m,loop,rest⟩ := bindRun tail
      obtain ⟨rows,names,unique⟩ := rowLoop (d := d) (fields := decls) loop
        (by checked_entry) List.nodup_nil
      simp only [List.append_nil] at names
      subst given
      refine ⟨?_,(List.reverse_perm _).nodup unique⟩
      cases base with
      | some base =>
        obtain ⟨_,_,spread,last⟩ := bindRun rest
        cases last
        exact .record init decl rows (.update spread)
      | none =>
        dsimp only at rest
        split at rest
        · obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction
        rename_i complete
        cases rest
        exact .record init decl rows (.whole (completeRow complete))
    · exact fallback tail
  · exact fallback run

theorem RowStart.scope {p args a} (start : RowStart d p args b a) :
    a.body = b.body ∧ a.within = b.within := by
  rcases start with rfl | ⟨_,_,_,_,_,_,inst⟩
  · exact ⟨rfl,rfl⟩
  · exact instGenericScope inst

/-- A shorthand never needs a child hypothesis. A spread only needs
one at the expected struct type, after checking all supplied fields. -/
theorem Construction.scope {p args w base}
    (run : Construction d b p args gs w base v z)
    (values : FieldScopes d gs)
    (spread : ∀ {e}, base = some e → ∀ id, KeepsScope (Check.exprAt d e (some (.def_ id)))) :
    z.body = b.body ∧ z.within = b.within := by
  cases run with
  | record start _ rows finish =>
    obtain ⟨written,owner⟩ := rows.scope values
    obtain ⟨input,caller⟩ := start.scope
    cases finish with
    | whole => exact ⟨written.trans input,owner.trans caller⟩
    | update expr =>
      obtain ⟨last,within⟩ := spread rfl _ expr
      exact ⟨last.trans (written.trans input),within.trans (owner.trans caller)⟩
  | variant start ctor _ rows _ note =>
    obtain ⟨input,caller⟩ := start.scope
    obtain ⟨resolved,outer⟩ := resolverScope ctor
    obtain ⟨written,owner⟩ := rows.scope values
    obtain ⟨last,within⟩ := noteScope note
    exact ⟨last.trans (written.trans (resolved.trans input)),
      within.trans (owner.trans (outer.trans caller))⟩

open BodyHistory.Pass (Progress step)

theorem RowStart.progress {p args a} (start : RowStart d p args b a) : Progress true b a := by
  rcases start with rfl | ⟨_,_,_,_,_,_,run⟩
  · exact .refl _
  · exact ((step d).instGenericAt _ _ _).progress run

theorem RowChecks.progress {fields} (rows : RowChecks d fields b gs z) : Progress true b z := by
  induction rows with
  | nil => exact .refl _
  | cons _ checked _ ih =>
    cases checked with
    | explicit expr => exact (((step d).exprAt _ _).progress expr).trans ih
    | shorthand path _ => exact (((step d).pathExprAt _ _).progress path).trans ih

/-- The effects around a checked row. A named payload resolves its
constructor before the first entry and records that same tag after
the last one. A spread is possible only on the record route. -/
inductive FieldRoute (d : Nat) (b : St) (p : _root_.Surface.Path) (args : List TypeExpr)
    (gs : Entries) (w : Option Check.Ty) (id : Nat) :
    Option SExpr → List Check.Field → St → St → St → Prop where
  | record {a fields m base mid} (start : RowStart d p args b a)
      (decl : a.types[id]!.kind = .struct fields)
      (finish : RowFinish d id fields gs m base mid) :
      FieldRoute d b p args gs w id base fields a m mid
  | named {a i u cs m mid} (start : RowStart d p args b a)
      (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (.def_ id,i),u))
      (ctors : (Check.variantCtors (.def_ id)).run u = .ok (cs,u))
      (complete : CompleteRow (cs.getD [])[i]!.fields gs)
      (note : (Check.noteRes p.span (.ctor (.def_ id) i)).run m = .ok ((),mid)) :
      FieldRoute d b p args gs w id none (cs.getD [])[i]!.fields u m mid

theorem FieldRoute.before {p args w id base fs a m mid}
    (route : FieldRoute d b p args gs w id base fs a m mid) :
    Progress true b a ∧ a.body = b.body ∧ a.within = b.within := by
  cases route with
  | record start => exact ⟨start.progress,start.scope⟩
  | named start ctor =>
    obtain ⟨scope,owner⟩ := resolverScope ctor
    exact ⟨start.progress.trans (((step d).resolveCtorAt _ _).progress ctor),
      scope.trans start.scope.1,owner.trans start.scope.2⟩

/-- The selected field is checked at u, after instantiation and the
written prefix. The suffix and optional spread end at the result of
the enclosing checker call, before its recording wrappers. -/
inductive WrittenField (d : Nat) (b : St) (p : _root_.Surface.Path) (args : List TypeExpr)
    (gs : Entries) (base : Option SExpr) (s : Span) (w : Option Check.Ty)
    (u : St) (x : Ident) (e : SExpr) (g : Check.Field) : Prop where
  | atEntry {pre rest a fields val v m mid raw} {id : Nat}
      (body : (Check.exprBodyAt (d+2) (.mk (.struct p args gs base) s) w).run b = .ok (raw,mid))
      (ty : raw.ty = .def_ id)
      (route : FieldRoute d b p args gs w id base fields a m mid)
      (position : gs = pre ++ (x,some e)::rest)
      (earlier : RowChecks d fields a pre u)
      (lookup : fields.find? (·.name == x.text) = some g)
      (expr : (Check.exprAt d e (some g.ty)).run u = .ok (val,v))
      (later : RowChecks d fields v rest m) :
      WrittenField d b p args gs base s w u x e g

/-- Unlike an explicit field, the spread starts after *all* entries.
Keep the same declaration and checker result as the enclosing record. -/
inductive CheckedSpread (d : Nat) (b : St) (p : _root_.Surface.Path) (args : List TypeExpr)
    (gs : Entries) (s : Span) (w : Option Check.Ty) (m : St) (e : SExpr) (id : Nat) : Prop where
  | atEnd {a fs raw mid v}
      (body : (Check.exprBodyAt (d+2) (.mk (.struct p args gs (some e)) s) w).run b =
        .ok (raw,mid))
      (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
      (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
      (run : (Check.exprAt d e (some (.def_ id))).run m = .ok (v,mid)) :
      CheckedSpread d b p args gs s w m e id

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
