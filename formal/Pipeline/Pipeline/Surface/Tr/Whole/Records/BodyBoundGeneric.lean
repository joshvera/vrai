import Pipeline.Surface.Tr.Whole.Records.BodyBoundNested

/-! F0019, #440. An instantiation reads its arguments before looking
up the instance. Trace a new endpoint in the declaration to the actual
alias, field or constructor payload visited on a cache miss. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory
open _root_.Surface.Check (St M BoundPayload)

namespace BoundOrigin
variable {s t a : St} {d : Nat} {P : TypeExpr → Prop} {key name : String}
  {value : BoundPayload} {tys : List Check.Ty} {sp : Span} {ty : Check.Ty}

/-- A list of checked field or payload types. Keep the actual states
on either side of the type that first supplied a stored endpoint. -/
structure TypeTrace (d : Nat) (P : TypeExpr → Prop) (s t : St) : Prop where
  progress : Pass.Progress true s t
  locate : ∀ {k v}, Inserted k v s t →
    ∃ te b z u, P te ∧ Pass.Progress true s b ∧ (Check.tyAt d te).run b = .ok (u,z) ∧
      Inserted k v b z ∧ Pass.Progress true z t

namespace TypeTrace

theorem empty : TypeTrace d P s s :=
  ⟨.refl _,fun hit => nomatch hit.absent.symm.trans hit.present⟩

theorem one {te} (src : P te) (run : (Check.tyAt d te).run s = .ok (ty,t)) :
    TypeTrace d P s t :=
  ⟨((Pass.step d).tyAt te).progress run,fun hit => ⟨te,s,t,ty,src,.refl _,run,hit,.refl _⟩⟩

theorem append (left : TypeTrace d P s a) (right : TypeTrace d P a t) :
    TypeTrace d P s t := by
  refine ⟨left.progress.trans right.progress,?_⟩
  intro k v hit
  rcases hit.cut right.progress.bounds with first | last
  · obtain ⟨x,b,z,u,src,pre,check,new,post⟩ := left.locate first
    exact ⟨x,b,z,u,src,pre,check,new,post.trans right.progress⟩
  obtain ⟨x,b,z,u,src,pre,check,new,post⟩ := right.locate last
  exact ⟨x,b,z,u,src,left.progress.trans pre,check,new,post⟩

theorem loop {α β : Type} {xs : List α} {init out : β} {step : α → β → M (ForInStep β)}
    (run : (forIn xs init step).run s = .ok (out,t))
    (each : ∀ x ∈ xs, ∀ b u z r, (step x b).run u = .ok (r,z) → TypeTrace d P u z) :
    TypeTrace d P s t := by
  induction xs generalizing s init with
  | nil => rw [List.forIn_nil] at run; cases run; exact empty
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,z,first,rest⟩ := bindRun run
    have head := each x (.head _) _ _ _ _ first
    cases r with
    | done => cases rest; exact head
    | yield => exact head.append (ih rest fun x mem => each x (.tail _ mem))

/-- The local fieldsOf loop of instTysAt, also used for named payloads. -/
def fieldsOf (d : Nat) (fields : List FieldDecl) : M (List Check.Field) := do
  let mut out : List Check.Field := []
  for f in fields do
    if out.any (·.name == f.name.text) then Check.err f.name.span s!"field {f.name.text} is declared twice"
    out := out ++ [⟨f.name.text, ← Check.tyAt d f.ty⟩]
  return out

theorem fields {fs out} (run : (fieldsOf d fs).run s = .ok (out,t))
    (src : ∀ f ∈ fs, P f.ty) : TypeTrace d P s t := by
  unfold fieldsOf at run
  obtain ⟨_,_,rows,ret⟩ := bindRun run
  cases ret
  refine loop rows ?_
  intro f mem _ _ _ _ hit
  dsimp only at hit
  split at hit
  · obtain ⟨_,_,err,_⟩ := bindRun hit; contradiction
  obtain ⟨_,_,check,done⟩ := bindRun hit
  cases done
  exact one (src _ mem) check

theorem positional {ts : List TypeExpr} {out}
    (run : ((ts.zip (List.range ts.length)).mapM (fun (p : TypeExpr × Nat) => (do
      let (te,j) := p
      return (⟨toString j, ← Check.tyAt d te⟩ : Check.Field) : M Check.Field))).run s = .ok (out,t))
    (src : ∀ te ∈ ts, P te) : TypeTrace d P s t := by
  generalize eq : ts.zip (List.range ts.length) = pairs at run
  have sub : ∀ p ∈ pairs, P p.1 := by
    rw [← eq]
    exact fun _ mem => src _ (List.of_mem_zip mem).1
  clear eq
  induction pairs generalizing s out with
  | nil => rw [List.mapM_nil] at run; cases run; exact empty
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨_,_,head,rest⟩ := bindRun run
    obtain ⟨_,_,tail,done⟩ := bindRun rest
    cases done
    obtain ⟨_,_,check,ret⟩ := bindRun head
    cases ret
    exact (one (sub _ (.head _)) check).append (ih tail fun p m => sub p (.tail _ m))

end TypeTrace
def PayloadType (c : CtorDecl) (te : TypeExpr) : Prop :=
  (∃ ts, c.payload = .positional ts ∧ te ∈ ts) ∨
    ∃ fs, c.payload = .named fs ∧ ∃ f ∈ fs, te = f.ty

namespace TypeTrace

def payloads (d : Nat) (item : TypeItem) (decls : List CtorDecl) : M (List Check.Ctor) := do
  let mut ctors : List Check.Ctor := []
  for c in decls do
    if ctors.any (·.name == c.name.text) then
      Check.err c.name.span s!"{item.name.text} has two constructors {c.name.text}"
    let fs ← match c.payload with
      | .none => pure []
      | .named fs => fieldsOf d fs
      | .positional ts => (ts.zip (List.range ts.length)).mapM fun (te,j) => do
          return (⟨toString j, ← Check.tyAt d te⟩ : Check.Field)
    ctors := ctors ++ [⟨c.name.text,fs⟩]
  return ctors

theorem variants {item cs out} (run : (payloads d item cs).run s = .ok (out,t))
    (src : ∀ c ∈ cs, ∀ te, PayloadType c te → P te) : TypeTrace d P s t := by
  unfold payloads at run
  obtain ⟨_,_,rows,ret⟩ := bindRun run
  cases ret
  refine loop rows ?_
  intro c mem _ _ _ _ hit
  dsimp only at hit
  split at hit
  · obtain ⟨_,_,err,_⟩ := bindRun hit; contradiction
  split at hit <;> obtain ⟨_,_,payload,done⟩ := bindRun hit <;> cases done
  · cases payload; exact empty
  · rename_i fs eq _
    exact fields payload fun f h => src _ mem _ (.inr ⟨fs,eq,f,h,rfl⟩)
  · rename_i ts eq _
    exact positional (ts := ts) payload fun te h => src _ mem _ (.inl ⟨ts,eq,h⟩)

end TypeTrace

inductive GenericPart (s : St) (name : String) : Nat → List Ident → TypeExpr → Prop where
  | field {r : StructItem} {u} {f : FieldDecl} (row : s.genericStructs.get? name = some (r,u))
      (mem : f ∈ r.fields) : GenericPart s name u r.typeParams f.ty
  | alias {r : TypeItem} {u te} (row : s.genericTypes.get? name = some (r,u))
      (kind : r.def_ = .alias te) : GenericPart s name u r.typeParams te
  | payload {r : TypeItem} {u cs c te} (row : s.genericTypes.get? name = some (r,u))
      (kind : r.def_ = .variant cs) (mem : c ∈ cs) (part : PayloadType c te) :
      GenericPart s name u r.typeParams te

/-- Project the located type back into the file containing the
declaration. The caller supplies the registration history for the two
generic tables, independently of the instance cache. -/
theorem GenericPart.source {st : St} {home params te}
    (part : GenericPart s name home params te)
    (structs : ∀ r, s.genericStructs.get? name = some (r,home) →
      home < st.units.size ∧ Item.struct r ∈ st.units[home]!.file.items)
    (types : ∀ r, s.genericTypes.get? name = some (r,home) →
      home < st.units.size ∧ Item.type r ∈ st.units[home]!.file.items) :
    DeclarationType st home te := by
  cases part with
  | field row mem =>
    obtain ⟨lt,decl⟩ := structs _ row
    exact .field lt decl mem
  | alias row kind =>
    obtain ⟨lt,decl⟩ := types _ row
    exact .alias lt decl kind
  | payload row kind mem arg =>
    obtain ⟨lt,decl⟩ := types _ row
    exact .payload lt decl kind mem arg

/-- Aliases push a pending key. Nominal instances reserve a row before
their fields are checked, so recursive references can hit that row. -/
inductive GenericStart (s : St) (name : String) (tys : List Check.Ty) (home : Nat) : St → Prop where
  | pending : GenericStart s name tys home {s with monoStack := (name,tys) :: s.monoStack}
  | reserve (mangled : String) (kind : Check.DefKind) : GenericStart s name tys home
      {s with
        types := s.types.push ⟨mangled,kind⟩
        typeUnits := s.typeUnits.push home
        monoTypes := ((name,tys),.def_ s.types.size) :: s.monoTypes
        monoOrigin := s.monoOrigin.insert s.types.size (name,tys)}

def GenericWrite (s : St) (name : String) (tys : List Check.Ty) (d : Nat)
    (key : String) (value : BoundPayload) : Prop :=
  ∃ home params te base b z u, GenericPart s name home params te ∧
    GenericStart s name tys home base ∧
    Pass.Progress true (declarationStart base home ((params.map (·.text)).zip tys)) b ∧
    (Check.tyAt d te).run b = .ok (u,z) ∧ Inserted key value b z

theorem Inserted.instantiation (hit : Inserted key value s t)
    (run : (Check.instTysAt (d+1) name tys sp).run s = .ok (ty,t)) :
    s.monoTypes.lookup (name,tys) = none ∧ GenericWrite s name tys d key value := by
  rw [Check.instTysAt.eq_def] at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  cases cache : s.monoTypes.lookup (name,tys) with
  | some old =>
    rw [cache] at run
    cases run
    exact nomatch hit.absent.symm.trans hit.present
  | none =>
    rw [cache] at run
    refine ⟨rfl,?_⟩
    obtain ⟨⟨shown,z⟩,showing,rest⟩ := bindResult run
    cases shownTypes showing
    clear run
    dsimp only at rest
    change StateT.run _ s = _ at rest
    rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
    split at rest
    · rename_i item u row
      obtain ⟨id,pre,alloc,more⟩ := bindRun rest
      obtain ⟨fs,w,body,last⟩ := bindRun more
      cases last
      have during : Inserted key value pre w := by cases alloc; exact ⟨hit.absent,hit.present⟩
      obtain ⟨q,checked,new⟩ := during.declaration body
      have tr : TypeTrace d (GenericPart s name u item.typeParams) _ _ :=
        TypeTrace.fields (d := d) (fs := item.fields) checked fun _ mem => .field row mem
      obtain ⟨_,_,_,_,src,prog,check,inserted,_⟩ := tr.locate new
      exact ⟨_,_,_,pre,_,_,_,src,by cases alloc; exact .reserve _ _,prog,check,inserted⟩
    rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
    split at rest
    · rename_i item u row
      split at rest
      · rename_i te kind
        rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
        split at rest
        · obtain ⟨_,_,err,_⟩ := bindRun rest; contradiction
        rw [StateT.run_bind,StateT.run_modify,pure_bind] at rest
        obtain ⟨_,w,body,last⟩ := bindRun rest
        cases last
        have during : Inserted key value {s with monoStack := (name,tys) :: s.monoStack} w :=
          ⟨hit.absent,hit.present⟩
        obtain ⟨q,checked,new⟩ := during.declaration body
        exact ⟨_,_,_,_,_,_,_,.alias row kind,.pending,.refl _,checked,new⟩
      · rename_i cs kind
        obtain ⟨id,pre,alloc,more⟩ := bindRun rest
        obtain ⟨ctors,w,body,last⟩ := bindRun more
        cases last
        have during : Inserted key value pre w := by cases alloc; exact ⟨hit.absent,hit.present⟩
        obtain ⟨q,checked,new⟩ := during.declaration body
        have tr : TypeTrace d (GenericPart s name u item.typeParams) _ _ :=
          TypeTrace.variants (d := d) (item := item) (cs := cs) checked
            fun _ mem _ arg => .payload row kind mem arg
        obtain ⟨_,_,_,_,src,prog,check,inserted,_⟩ := tr.locate new
        exact ⟨_,_,_,pre,_,_,_,src,by cases alloc; exact .reserve _ _,prog,check,inserted⟩
      · contradiction
    · contradiction

/-- Type resolution can change the current unit and substitution when
it follows a declaration. Only these lookup tables have to agree. -/
structure TypeScope (st s : St) : Prop where
  names : st.names = s.names
  types : st.genericTypes = s.genericTypes
  structs : st.genericStructs = s.genericStructs

variable {g : Graph} {m : String} {st : St} {w : History g m st}

theorem TypeScope.advance (same : TypeScope st s) (pre : Pass.Progress true s a) :
    TypeScope st a :=
  ⟨same.names.trans (pre.names rfl).1.symm,same.types.trans (pre.tables rfl).generic.symm,
    same.structs.trans (pre.names rfl).2.symm⟩

/-- Locate the checked child in its declaring file, retaining the
environment facts needed to follow any further type references. -/
theorem GenericWrite.locate (hit : GenericWrite s name tys d key value)
    (p : Phases w) (same : TypeScope st s) :
    ∃ home te b z u, DeclarationType st home te ∧ b.cur = home ∧ TypeScope st b ∧
      b.consts = s.consts ∧ (Check.tyAt d te).run b = .ok (u,z) ∧ Inserted key value b z := by
  obtain ⟨home,params,te,base,b,z,u,part,start,pre,check,write⟩ := hit
  refine ⟨home,te,b,z,u,part.source ?_ ?_,pre.cur,?_,?_,check,write⟩
  · intro r row
    rw [← same.structs] at row
    obtain ⟨lt,mem,_⟩ := (genericRows p).2 _ _ _ row
    exact ⟨lt,mem⟩
  · intro r row
    rw [← same.types] at row
    obtain ⟨lt,mem,_⟩ := (genericRows p).1 _ _ _ row
    exact ⟨lt,mem⟩
  · refine TypeScope.advance ?_ pre
    cases start <;> exact ⟨same.names,same.types,same.structs⟩
  · rw [pre.constants]
    cases start <;> rfl

theorem GenericWrite.source (hit : GenericWrite s name tys d key value)
    (p : Phases w) (same : TypeScope st s) :
    ∃ home te b z u, DeclarationType st home te ∧ b.cur = home ∧ TypeScope st b ∧
      (Check.tyAt d te).run b = .ok (u,z) ∧ Inserted key value b z := by
  obtain ⟨_,_,_,_,_,src,unit,scope,_,run,new⟩ := hit.locate p same
  exact ⟨_,_,_,_,_,src,unit,scope,run,new⟩

end BoundOrigin

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
