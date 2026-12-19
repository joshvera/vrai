import Pipeline.Surface.Tr.Whole.Records.CheckerTypeKeys

/-! F0019, #440. The constructor loop publishes each index before
installing its variant. Track the partial list until setKind finishes,
then exclude every later write by declaration name. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
open _root_.Surface
open _root_.Surface.Check (St M Ctor)
open BodyLimits.Declaration (Key)
open BodyHistory (bindRun)

variable {s t z : St} {keys more : List Key} {k : String} {id i : Nat}
  {cs : List Ctor} {row : Check.TypeDef}

abbrev CtorTable := Std.HashMap String (List (Nat × Nat))

/-- A global name can acquire additional owners. Keep all earlier
owner/index pairs without assuming the final name is unambiguous. -/
def Published (a b : CtorTable) : Prop :=
  ∀ k, a.getD k [] ⊆ b.getD k []

namespace Published
variable {a b c : CtorTable}

theorem refl : Published a a := fun _ => List.Subset.refl _

theorem trans (x : Published a b) (y : Published b c) : Published a c :=
  fun k => List.Subset.trans (x k) (y k)

theorem insert {k row} : Published a (a.insert k (a.getD k [] ++ [row])) := by
  intro q pair hit
  rw [Std.HashMap.getD_insert]
  split
  · rename_i eq
    cases eq_of_beq eq
    exact List.mem_append_left _ hit
  exact hit

theorem singleton (trail : Published a b) (hit : a.get? k = some [(id,i)]) :
    (id,i) ∈ b.getD k [] := by
  apply trail k
  rw [Std.HashMap.getD_eq_getD_getElem?,← Std.HashMap.get?_eq_getElem?,hit]
  exact List.mem_cons_self
end Published

def Pending (s : St) (id : Nat) (k : String) :=
  Reserved s.types id k ∧ (VariantName s.units k → s.types[id]? = some ⟨k,.variant []⟩)

structure Ready (s : St) (keys : List Key) : Prop where
  names : ∀ k id, s.names.get? k = some (.def_ id) →
    (s.types[id]?).map Check.TypeDef.name = some k
  pending : ∀ k id, s.names.get? k = some (.def_ id) → .typeName k ∈ keys → Pending s id k
  published : ∀ k id i, (id,i) ∈ s.ctors.getD k [] →
    ∃ name cs, s.types[id]? = some ⟨name,.variant cs⟩ ∧ i < cs.length ∧ .typeName name ∉ keys

/-- A later declaration can make an unqualified name ambiguous. It
does not invalidate an index resolved before the second publication. -/
theorem Ready.single (h : Ready s keys) (k : String) (id i : Nat)
    (hit : s.ctors.get? k = some [(id,i)]) :
    ∃ name cs, s.types[id]? = some ⟨name,.variant cs⟩ ∧ i < cs.length ∧ .typeName name ∉ keys := by
  exact h.published k id i (Published.refl.singleton hit)

theorem Ready.less (h : Ready s keys) (sub : more ⊆ keys) : Ready s more := by
  refine ⟨h.names,fun k id hit mem => h.pending k id hit (sub mem),?_⟩
  intro k id i hit
  obtain ⟨x,cs,slot,lt,out⟩ := h.published _ _ _ hit
  exact ⟨x,cs,slot,lt,fun p => out (sub p)⟩

theorem Tables.slot (later : Tables s t) (slot : s.types[id]? = some row) :
    t.types[id]? = some row :=
  (later.rows id (Array.getElem?_eq_some_iff.mp slot).choose).trans slot

theorem Ready.later (h : Ready s keys) (later : Tables s t) : Ready t keys := by
  refine ⟨?_,?_,?_⟩
  · intro k id name
    rw [later.names] at name
    obtain ⟨r,slot,eq⟩ := Option.map_eq_some_iff.mp (h.names _ _ name)
    exact Option.map_eq_some_iff.mpr ⟨r,later.slot slot,eq⟩
  · intro k id hit mem
    rw [later.names] at hit
    obtain ⟨⟨kind,slot,empty⟩,variant⟩ := h.pending _ _ hit mem
    exact ⟨⟨kind,later.slot slot,empty⟩,fun name => later.slot (variant (later.units ▸ name))⟩
  · intro k id i hit
    rw [later.globals] at hit
    obtain ⟨x,cs,slot,lt,out⟩ := h.published _ _ _ hit
    exact ⟨x,cs,later.slot slot,lt,out⟩

/-- The new entries are all for this owner and below the length of
its partial list. The earlier type rows have not been overwritten. -/
private structure Building (s t : St) (id n : Nat) : Prop where
  tables : Tables s {t with ctors := s.ctors}
  published : ∀ k j i, (j,i) ∈ t.ctors.getD k [] →
    (j,i) ∈ s.ctors.getD k [] ∨ j = id ∧ i < n

private theorem Building.start (later : Tables s t) : Building s t id 0 := by
  refine ⟨later.trans (.same rfl rfl rfl later.globals.symm rfl rfl rfl),?_⟩
  intro k j i hit
  exact .inl (by rwa [later.globals] at hit)

private theorem Building.push {n : Nat} (h : Building s t id n)
    (later : Tables t z) (key : String) :
    Building s {z with ctors := z.ctors.insert key (z.ctors.getD key [] ++ [(id,n)])} id (n+1) := by
  refine ⟨h.tables.trans ⟨later.units,later.names,later.generic,rfl,later.size,
    later.rows,later.origin,later.cache⟩,?_⟩
  intro q j i hit
  rw [Std.HashMap.getD_insert] at hit
  have old (prev : (j,i) ∈ z.ctors.getD q []) :
      (j,i) ∈ s.ctors.getD q [] ∨ j = id ∧ i < n+1 := by
    rw [later.globals] at prev
    exact (h.published _ _ _ prev).imp_right fun a => ⟨a.1,Nat.lt_succ_of_lt a.2⟩
  split at hit
  · rename_i eq
    cases eq_of_beq eq
    rcases List.mem_append.mp hit with prev | last
    · exact old prev
    cases List.mem_singleton.mp last
    exact .inr ⟨rfl,Nat.lt_succ_self _⟩
  exact old hit

private theorem Building.finish {kind : Check.DefKind} {n : Nat}
    (h : Building s t id n) (pre : Ready s (.typeName k :: keys))
    (name : s.names.get? k = some (.def_ id)) (fresh : .typeName k ∉ keys)
    (rows : ∀ i, i < n → ∃ cs, kind = .variant cs ∧ i < cs.length)
    (write : (Check.setKind id kind).run t = .ok ((),z)) : Ready z keys := by
  obtain ⟨r,slot,eq⟩ := Option.map_eq_some_iff.mp (pre.names _ _ name)
  have here : t.types[id]? = some r := h.tables.slot slot
  have prev : Ready {t with ctors := s.ctors} (.typeName k :: keys) := pre.later h.tables
  cases write
  constructor
  · intro x j hit
    have own := prev.names x j hit
    simp only [Array.getElem?_modify]
    split
    · simpa [Option.map_map,Function.comp_def] using own
    · exact own
  · intro x j hit mem
    obtain ⟨⟨kind,old,empty⟩,variant⟩ := prev.pending x j hit (.tail _ mem)
    have ne : id ≠ j := by
      rintro rfl
      rw [here] at old
      cases old
      exact fresh (by rwa [← eq])
    refine ⟨⟨kind,by rw [Array.getElem?_modify,ite_eq_right ne]; exact old,empty⟩,?_⟩
    intro v
    rw [Array.getElem?_modify,ite_eq_right ne]
    exact variant v
  · intro key j i hit
    simp only [Array.getElem?_modify]
    rcases h.published key j i hit with old | ⟨rfl,lt⟩
    · obtain ⟨x,cs,pos,room,out⟩ := pre.published _ _ _ old
      have ne : id ≠ j := by
        rintro rfl
        rw [slot] at pos
        cases pos
        exact out (by rw [← eq]; exact .head _)
      rw [ite_eq_right ne]
      exact ⟨_,_,h.tables.slot pos,room,fun mem => out (.tail _ mem)⟩
    · obtain ⟨cs,rfl,room⟩ := rows i lt
      rw [ite_eq_left rfl,here]
      exact ⟨r.name,cs,rfl,room,by rwa [eq]⟩

def extendVariant (owner : Ident) (id : Nat) (pair : CtorDecl × Nat) (cs : List Ctor) :
    M (ForInStep (List Ctor)) := do
  let (d,i) := pair
  if cs.any (·.name == d.name.text) then
    Check.err d.name.span s!"{owner.text} has two constructors {d.name.text}"
  let fs ← match d.payload with
    | .none => pure []
    | .named fs => Check.fields fs
    | .positional ts => (ts.zip (List.range ts.length)).mapM fun (te,j) => do
        return (⟨toString j,← Check.ty te⟩ : Check.Field)
  let key ← Check.q d.name.text
  modify fun s => {s with ctors := s.ctors.insert key (s.ctors.getD key [] ++ [(id,i)])}
  return .yield (cs ++ [⟨d.name.text,fs⟩])

private theorem build {x out} {ds : List CtorDecl} (h : Building s t id cs.length)
    (run : (forIn (ds.zip (List.range' cs.length ds.length)) cs (extendVariant x id)).run t =
      .ok (out,z)) : Building s z id out.length := by
  induction ds generalizing t cs with
  | nil => cases run; exact h
  | cons d ds ih =>
    rw [List.length_cons,List.range'_succ,List.zip_cons_cons,List.forIn_cons] at run
    obtain ⟨_,_,first,last⟩ := bindRun run
    unfold extendVariant at first
    dsimp only at first
    split at first
    · contradiction
    split at first
    all_goals
      obtain ⟨fs,u,field,tail⟩ := bindRun first
      have later : Tables t u := by refine (show Safe _ from ?_).tables field; checker_effect
      obtain ⟨name,_,key,next⟩ := bindRun tail
      cases key
      obtain ⟨_,_,write,done⟩ := bindRun next
      cases write; cases done
      let k := u.units[u.cur]!.pre ++ d.name.text
      refine ih (cs := cs ++ [⟨d.name.text,fs⟩]) (t :=
        {u with ctors := u.ctors.insert k (u.ctors.getD k [] ++ [(id,cs.length)])}) ?_ ?_
      · rw [List.length_append]; exact h.push later _
      · rw [List.length_append]; exact last

/-- The names used by the type-definition pass are a subset of the
declarations whose distinctness selection checks. -/
def OrderedTypes (units : Array Check.SrcUnit) : Prop :=
  ((List.range units.size).flatMap (ownerKeys units)).Nodup

def markPlain (id : Nat) (fields : List FieldDecl) : M PUnit :=
  forIn fields PUnit.unit fun field _ => do
    if let .mk (.anyTrait ⟨[i], _⟩ []) _ := field.ty then
      modify fun st => { st with plainFields := st.plainFields.insert (id, field.name.text) (.iface i.text) }
    return .yield PUnit.unit

/-- Retain the operations surrounding each fill. The index traversal
also runs for unselected inputs, so the slot guarantee is conditional
on the very same declaration check used by the registry. -/
inductive Fills : St → St → Prop where
  | refl {s : St} : Fills s s
  | trans {s t z : St} : Fills s t → Fills t z → Fills s z
  | unit (s : St) (i : Nat) : Fills s {s with cur := i}
  | fields {s t z : St} {id : Nat} {k : String} {xs : List FieldDecl} {fs : List Check.Field}
      (read : (Check.fields xs).run s = .ok (fs,t))
      (blank : OrderedTypes t.units → Reserved t.types id k)
      (write : (Check.setKind id (.struct fs)).run t = .ok ((),z)) : Fills s z
  | ctors {s t z : St} {id : Nat} {k : String} {ds : List CtorDecl} {x : Ident} {cs : List Ctor}
      (owner : s.names.get? k = some (.def_ id))
      (read : (forIn (ds.zip (List.range ds.length)) [] (extendVariant x id)).run s = .ok (cs,t))
      (blank : OrderedTypes t.units → Reserved t.types id k)
      (initial : OrderedTypes t.units → t.types[id]? = some ⟨k,.variant []⟩)
      (write : (Check.setKind id (.variant cs)).run t = .ok ((),z)) : Fills s z
  | mark {s t : St} {id : Nat} {xs : List FieldDecl}
      (write : (markPlain id xs).run s = .ok (PUnit.unit,t)) : Fills s t
  | alias {s t : St} {x : Ident} {ty : Check.Ty}
      (read : (Check.namedType x).run s = .ok (ty,t)) : Fills s t

private def FillStage (s : St) (keys : List Key) :=
  OrderedTypes s.units → Ready s keys ∧ keys.Nodup

private theorem FillStage.drop (pre : FillStage s (.typeName k :: keys)) : FillStage s keys := by
  intro ok
  exact ⟨(pre ok).1.less (List.subset_cons_of_subset _ (List.Subset.refl _)),
    (List.nodup_cons.mp (pre ok).2).2⟩

private theorem FillStage.after (pre : FillStage s keys) (post : Tables s t) : FillStage t keys := by
  intro ok
  rw [post.units] at ok
  exact ⟨(pre ok).1.later post,(pre ok).2⟩

private theorem Building.blank {n} (h : Building s t id n)
    (pre : FillStage s (.typeName k :: keys)) (hit : s.names.get? k = some (.def_ id)) :
    OrderedTypes t.units → Reserved t.types id k := by
  intro ok
  obtain ⟨⟨kind,slot,empty⟩,_⟩ := (pre (h.tables.units ▸ ok : OrderedTypes s.units)).1.pending _ _ hit (.head _)
  exact ⟨kind,h.tables.slot slot,empty⟩

private theorem Building.post {kind n} (h : Building s t id n)
    (pre : FillStage s (.typeName k :: keys)) (hit : s.names.get? k = some (.def_ id))
    (rows : ∀ i, i < n → ∃ cs, kind = Check.DefKind.variant cs ∧ i < cs.length)
    (write : (Check.setKind id kind).run t = .ok ((),z)) : FillStage z keys := by
  intro ok
  have same : z.units = s.units := by cases write; exact h.tables.units
  rw [same] at ok
  obtain ⟨fresh,rest⟩ := List.nodup_cons.mp (pre ok).2
  exact ⟨h.finish (pre ok).1 hit fresh rows write,rest⟩

private theorem along {α : Type} {xs : List α}
    {f : α → PUnit → M (ForInStep PUnit)} (ks : α → List Key)
    (run : (forIn xs PUnit.unit f).run s = .ok (PUnit.unit,t))
    (pre : FillStage s (xs.flatMap ks ++ keys))
    (one : ∀ x ∈ xs, ∀ b z r tail, b.units = s.units → b.cur = s.cur →
      FillStage b (ks x ++ tail) →
      (f x PUnit.unit).run b = .ok (r,z) → r = .yield PUnit.unit ∧ FillStage z tail ∧ Fills b z ∧
      z.units = b.units ∧ z.cur = b.cur) :
    FillStage t keys ∧ Fills s t ∧ t.units = s.units ∧ t.cur = s.cur := by
  induction xs generalizing s with
  | nil => rw [List.forIn_nil] at run; cases run; exact ⟨pre,.refl,rfl,rfl⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,b,first,last⟩ := bindRun run
    rw [List.flatMap_cons,List.append_assoc] at pre
    obtain ⟨rfl,post,step,units,cur⟩ := one x (.head _) s b r _ rfl rfl pre first
    obtain ⟨out,rest,us,c⟩ := ih last post
      (fun x mem a z r tail hu hc => one x (.tail _ mem) a z r tail (hu.trans units) (hc.trans cur))
    exact ⟨out,step.trans rest,us.trans units,c.trans cur⟩

set_option maxHeartbeats 1500000 in
theorem definitionFills (run : Check.defineTypes.run s = .ok ((),t))
    (h : Owners s ∧ ∀ k, VariantName s.units k → VariantSlot s k) : (OrderedTypes s.units → Ready t []) ∧ Fills s t := by
  have init : Ready s ((List.range s.units.size).flatMap (ownerKeys s.units) ++ []) := by
    refine ⟨?_,?_,?_⟩
    · intro k i hit
      obtain ⟨_,row,_⟩ := h.1.named _ _ hit
      rw [row]; rfl
    · intro k i hit _
      refine ⟨h.1.named k i hit,?_⟩
      intro name
      obtain ⟨_,eq,slot⟩ := h.2 k name
      cases hit.symm.trans eq
      exact slot
    intro _ _ _ hit
    rw [h.1.empty] at hit
    simp at hit
  unfold Check.defineTypes at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,z,units,last⟩ := bindRun run
  cases last
  suffices FillStage t [] ∧ Fills s t ∧ t.units = s.units ∧ t.cur = s.cur from
    ⟨fun ok => (this.1 (by rwa [this.2.2.1])).1,this.2.1⟩
  refine along (ownerKeys s.units) units (fun ok => ⟨init,by rwa [List.append_nil]⟩) ?_
  intro i imem b z r rest hu _ pre first
  have sameUnits := hu
  clear units run
  obtain ⟨⟨⟩,_,body,last⟩ := bindRun first
  cases last
  obtain ⟨endState,inside,rfl⟩ := inUnitEffect body
  let start := {b with cur := i}
  let un := b.units[i]!
  have init : FillStage start (un.file.items.flatMap (itemKeys un.pre) ++ rest) := by
    intro ok
    rw [← hu] at pre
    obtain ⟨state,nd⟩ := pre ok
    exact ⟨⟨state.names,state.pending,state.published⟩,nd⟩
  obtain ⟨_,_,read,inside⟩ := bindRun inside
  cases read
  obtain ⟨⟨⟩,_,items,done⟩ := bindRun inside
  cases done
  suffices FillStage endState rest ∧ Fills start endState ∧ endState.units = b.units ∧ endState.cur = i by
    obtain ⟨post,walk,us,_⟩ := this
    refine ⟨rfl,?_,(Fills.unit b i).trans (walk.trans (.unit _ _)),us,rfl⟩
    intro ok
    obtain ⟨state,nd⟩ := post ok
    exact ⟨⟨state.names,state.pending,state.published⟩,nd⟩
  refine along (itemKeys un.pre) items init ?_
  intro item member u v r tail units cur hu run
  have key : un.pre = u.units[u.cur]!.pre := by rw [units,cur]
  have eff : Progress false u v := by
    refine (show ∀ x, From false x _ from ?_) u (.refl _) run
    checker_effect
  suffices r = .yield PUnit.unit ∧ FillStage v tail ∧ Fills u v from
    ⟨this.1,this.2.1,this.2.2,congrArg BodyLimits.Cache.Source.units eff.input,eff.cur⟩
  clear eff items first body
  cases item <;> try (cases run; exact ⟨rfl,hu,.refl⟩)
  all_goals
    rw [key] at hu
    simp only [itemKeys,List.singleton_append] at hu
    have less := hu.drop
    dsimp only at run
  case struct x =>
    obtain ⟨_,_,get,after⟩ := bindRun run
    cases get
    obtain ⟨_,_,read,after⟩ := bindRun after
    cases read
    split at after
    · rename_i id hit
      obtain ⟨fs,m,fields,after⟩ := bindRun after
      obtain ⟨⟨⟩,p,write,after⟩ := bindRun after
      have built := Building.start (id := id) ((Safe.fields _).tables fields)
      have posted := built.post hu hit (by intro i lt; omega) write
      have step := Fills.fields fields (built.blank hu hit) write
      split at after
      · obtain ⟨⟨⟩,_,mark,done⟩ := bindRun after
        cases done
        exact ⟨rfl,posted.after (by refine (show Safe _ from ?_).tables mark; checker_effect),
          step.trans (.mark (id := id) (xs := x.fields) mark)⟩
      · cases after; exact ⟨rfl,posted,step⟩
    · cases after; exact ⟨rfl,less,.refl⟩
  case type x =>
    split at run
    · cases run; exact ⟨rfl,less,.refl⟩
    split at run
    · rename_i generic _ ds variant
      obtain ⟨_,_,get,after⟩ := bindRun run
      cases get
      obtain ⟨_,_,read,after⟩ := bindRun after
      cases read
      split at after
      · rename_i id hit
        obtain ⟨cs,m,loop,next⟩ := bindRun after
        obtain ⟨⟨⟩,_,write,done⟩ := bindRun next
        cases done
        have built := build (x := x.name) (ds := ds) (cs := []) (out := cs) (z := m)
          (Building.start (s := u) (id := id) (.refl _)) (by
            rw [List.length_nil,← List.range_eq_range']; exact loop)
        refine ⟨rfl,built.post hu hit (fun _ lt => ⟨_,rfl,lt⟩) write,
          .ctors (x := x.name) (ds := ds) hit loop (built.blank hu hit) ?_ write⟩
        intro ordered
        have row := (hu (built.tables.units ▸ ordered)).1.pending _ _ hit (.head _)
        apply built.tables.slot
        apply row.2
        rw [units,cur]
        exact ⟨i,by rwa [sameUnits],x,member,by simpa using generic,⟨ds,variant⟩,rfl⟩
      · cases after; exact ⟨rfl,less,.refl⟩
    · obtain ⟨_,_,read,done⟩ := bindRun run
      cases done
      exact ⟨rfl,less.after ((Safe.namedType _).tables read),.alias read⟩
    · cases run; exact ⟨rfl,less,.refl⟩

theorem defineRegistry (run : Check.defineTypes.run s = .ok ((),t))
    (h : Owners s ∧ ∀ k, VariantName s.units k → VariantSlot s k) (nd : OrderedTypes s.units) : Ready t [] :=
  (definitionFills run h).1 nd

theorem beforeDefinition {a b c : St}
    (owners : Owners s) (types : Check.declareTypes.run s = .ok ((),a))
    (consts : (Check.declareConsts false).run a = .ok ((),b))
    (givens : Check.checkGivens.run b = .ok ((),c)) : Owners c ∧ ∀ k, VariantName c.units k → VariantSlot c k := by
  have init := declaredOwners owners types
  have pre := (installConstants consts).2.2.2.2.trans (Safe.checkGivens.tables givens)
  refine ⟨⟨pre.globals.trans init.empty,?_⟩,?_⟩
  case refine_2 =>
    intro k name
    rw [pre.units] at name
    obtain ⟨i,hit,slot⟩ := declaredVariant owners types name
    exact ⟨i,by rwa [pre.names],pre.slot slot⟩
  intro k id hit
  rw [pre.names] at hit
  obtain ⟨kind,slot,blank⟩ := init.named _ _ hit
  exact ⟨kind,pre.slot slot,blank⟩

theorem registry {g model st} (w : History g model st)
    {rs} (selected : BodyLimits.roots st = .ok rs) : Ready st [] := by
  obtain ⟨ph⟩ := phases w
  have setup := ph.setup
  unfold declarations at setup
  obtain ⟨_,a,types,h⟩ := bindRun setup
  obtain ⟨⟨⟩,b,consts,h⟩ := bindRun h
  obtain ⟨_,c,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,d,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨_,f,derived,h⟩ := bindRun h
  obtain ⟨_,_,specs,finish⟩ := bindRun h
  have owners : Owners w.source := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    exact ⟨rfl,by intro k i hit; simp [BodyEntry.recordingStart] at hit⟩
  have names := beforeDefinition owners types consts givens
  have after := (declare calls).tables.trans ((Safe.declareDerived.tables derived).trans
    ((Safe.declareSpecs.tables specs).trans ((Safe.defineConsts.tables finish).trans
    (intervals ph).total.toTables)))
  have env : st.units = c.units := after.units.trans
    (congrArg BodyLimits.Cache.Source.units (Safe.defineTypes _ (.refl _) defs).input)
  refine (defineRegistry defs names ?_).later after
  rw [← env]
  exact ownerKeysUnique (BodyLimits.roots_distinctDeclarations selected)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
