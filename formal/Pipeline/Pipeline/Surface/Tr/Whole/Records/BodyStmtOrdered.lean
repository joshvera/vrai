import Pipeline.Surface.Tr.Whole.Records.BodyStmtAgreement
import Pipeline.Surface.Tr.Whole.Records.BodyPatternFailure
import Pipeline.Surface.Tr.Whole.Records.CheckerIndexVisits

/-! F0019, #440. Preserve each probe against the committed state.
Earlier siblings may fill alias caches or allocate nominal types. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M)
open Front (CTy)
open BodyHistory
open BodyHistory.Index (Good Bound)
open BodyHistory.Pass (Tables step)

variable {a : Cx} {b m u z : St} {d : Nat} {q : Pattern} {t : CTy}
  {path : _root_.Surface.Path} {pat : Check.IPat} {s : Span}

/-- The row and its origin are stable from allocation onwards. -/
def Allocated (b : St) (t : CTy) := ∀ id, t = .def_ id → id < b.types.size

private theorem allocated (valid : Good (Index.extent b) t) : Allocated b t := by
  rintro i rfl
  exact Good.allocated valid

private theorem rowsEq (later : Tables b z) (valid : Allocated b t) :
    variants b t = variants z t := by
  cases t <;> try rfl
  case def_ id =>
    simp only [variants,getElem!_def,later.rows id (valid id rfl)]

/-- The resolver can extend the type array. Only the declaration
already allocated for this scrutinee must agree at the two reads.
In particular the global constructor map need not be compared. -/
theorem resolvedFields {i : Nat} {name fs}
    (input : Good (Index.extent b) t)
    (row : ∀ id, t = .def_ id → a.st.types[id]? = b.types[id]?)
    (hit : (Check.resolveCtorAt d path (some t)).run b = .ok (some (t,i),m))
    (found : a.lookupCtor t path = some (i,name,fs)) :
    fs = ((variants m t).getD [])[i]!.fields := by
  have start := allocated input
  have stepTables := ((step d).resolveCtorAt _ _).tables hit
  have same : variants m t = variants a.st t := by
    rw [← rowsEq stepTables start]
    cases t <;> try rfl
    case def_ id => simp only [variants,getElem!_def,row id rfl]
  obtain ⟨cs,table,index⟩ := lookupIndex found
  rw [ctorInfo,← same] at table
  cases decl : variants m t with
  | none => rw [decl] at table; contradiction
  | some ks =>
    rw [decl] at table
    cases table
    rw [rows,List.getElem?_map] at index
    obtain ⟨k,atIndex,eq⟩ := Option.map_eq_some_iff.mp index
    cases eq
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
    simp only [Option.getD_some,getElem!_pos ks i lt]

/-- A successful constructor table read rules out the struct branch at both
reads of the named pattern, even if the registry has grown. -/
theorem namedMisses {cs}
    (input : Good (Index.extent b) t)
    (row : ∀ id, t = .def_ id → a.st.types[id]? = b.types[id]?)
    (table : a.ctorInfo t = .ok cs) :
    (Check.structFields t).run b = .ok (none,b) ∧ (a.structFields t).isOk = false := by
  rw [ctorInfo] at table
  cases t <;> try exact ⟨rfl,rfl⟩
  case def_ id =>
    have lt := Good.allocated input
    simp only [Check.structFields,Check.defOf,StateT.run_bind,StateT.run_get,pure_bind,
      StateT.run_pure,Cx.structFields,variants,getElem!_def,row id rfl,
      Array.getElem?_eq_getElem lt] at table ⊢
    revert table
    obtain ⟨_,kind⟩ := b.types[id]
    intro table
    cases kind <;> first | exact ⟨rfl,rfl⟩ | contradiction

def Registry (st : St) : Prop :=
  ∀ key id i, st.ctors.get? key = some [(id,i)] →
    ∃ cs k, variants st (.def_ id) = some cs ∧ cs[i]? = some k

theorem registered {g model st} (w : BodyHistory.History g model st)
    {rs} (selected : BodyLimits.roots st = .ok rs) : Registry st := by
  intro k id i hit
  obtain ⟨name,cs,row,lt,_⟩ := (BodyHistory.Pass.registry w selected).single _ _ _ hit
  exact ⟨cs,cs[i],by simp [variants,getElem!_def,row],List.getElem?_eq_getElem lt⟩

private theorem prefixOf (cur : b.cur = a.unit) (later : Tables b a.st)
    (valid : Allocated b t) (reg : Registry a.st)
    (post : ∀ i m j x y, Check.scopedPath.go b b.cur path.segments = (j,[y,x]) →
      (Check.resolveCtorAt d path (some t)).run b = .ok (some (t,i),m) → Tables m a.st) :
    Prefix a d b path t := by
  have rows := rowsEq later valid
  refine ⟨⟨cur,later.units.symm,rows,later.globals.symm⟩,later.names.symm,
    later.generic.symm,fun i h => (later.origin i (valid i h)).symm,?_,?_⟩
  · rintro key id i rfl hit
    rw [rows]
    exact reg _ _ _ (by rwa [later.globals])
  intro j y x k target home i m whereAt _ _ name actual alias
  have after := post i m j x y whereAt actual
  generalize hd : d - 1 = depth at alias
  cases depth with
  | zero => rw [Check.typeNamedAt.eq_def] at alias; contradiction
  | succ n =>
    obtain ⟨effect,owner,body,cached⟩ := BodyHistory.Pass.aliasRun
      (step n).bareAliasStepAt (step n).tyAt alias
    have hit := after.cache _ _ (cached _ _ name)
    have named : (replay a).names.get? k = some (.alias target home) := by
      change a.st.names.get? k = _
      rwa [later.names]
    refine ⟨⟨owner,effect.cur,effect.record,by rw [body],by rw [body],by rw [body]⟩,
      rowsEq after (fun i eq => Nat.lt_of_lt_of_le (valid i eq) (effect.tables rfl).size),
      replay a,?_,replayVariants a t⟩
    exact BodyHistory.Pass.aliasCached named hit y (checkDepth-2)

private theorem barePost
    (run : (Check.patternAt (d+1) (.mk (.path path) s) t none).run b = .ok (pat,z))
    {i j x y} (whereAt : Check.scopedPath.go b b.cur path.segments = (j,[y,x]))
    (actual : (Check.resolveCtorAt d path (some t)).run b = .ok (some (t,i),m)) :
    Tables m z := by
  rw [Check.patternAt.eq_def] at run
  obtain ⟨cs,u,read,flow⟩ := bindRun run
  rw [variantRun] at read
  cases read
  dsimp only at flow
  rw [probeThen] at flow
  obtain ⟨opt,w,probe,rest⟩ := bindRun flow
  cases h : variants b t with
  | none =>
    rw [h] at probe
    cases probe
    obtain ⟨_,_,get,rest⟩ := bindRun rest
    cases get
    split at rest
    · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    rename_i short
    have bound : path.segments.length ≤ 1 := by
      apply Classical.byContradiction; intro high
      have gt : path.segments.length > 1 := by omega
      simp [gt] at short
    rw [Check.scopedPath.go.eq_def] at whereAt
    split at whereAt
    · rename_i eq; rw [eq] at bound; simp at bound
    · simp only [Prod.mk.injEq] at whereAt; rw [whereAt.2] at bound; simp at bound
  | some cs =>
    rw [h] at probe
    change tryCatch ((Check.resolveCtorAt d path (some t)).run b)
      (fun _ => Except.ok (none,b)) = _ at probe
    rw [actual] at probe
    cases probe
    obtain ⟨_,_,table,after⟩ := bindRun rest
    rw [variantRun] at table
    cases table
    split at after
    · obtain ⟨_,_,_,bad⟩ := bindRun after; contradiction
    split at after
    · cases after; exact .same rfl rfl rfl rfl rfl rfl rfl
    · contradiction

open BodyLayout (PatternKnown FieldsKnown)

private def Ready (a : Cx) := a.unit < a.st.units.size ∧ a.st.opaqueTys = []

private def AtDepth (a : Cx) (d : Nat) : Prop :=
  ∀ {b p t pat z}, (Check.patternAt d p t none).run b = .ok (pat,z) →
    Index.State (Index.extent b) b → Good (Index.extent b) t →
    b.cur = a.unit → Tables z a.st → Prefixes a d b p t ∧ (Ready a → PatternKnown a p t)

private theorem listed {qs : List (Pattern × CTy)} {pats}
    (ih : AtDepth a d) (checks : (checkList d qs).run b = .ok (pats,z))
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) qs)
    (unit : b.cur = a.unit) (later : Tables z a.st) :
    Tables b a.st ∧ Each d (Prefixes a d) b qs ∧ (Ready a → FieldsKnown a qs) := by
  unfold checkList at checks
  induction qs generalizing b pats with
  | nil => cases checks; exact ⟨later,True.intro,by intro _ _ mem; contradiction⟩
  | cons pair qs more =>
    obtain ⟨p,t⟩ := pair
    rw [List.mapM_cons] at checks
    obtain ⟨pat,m,head,rest⟩ := bindRun checks
    obtain ⟨_,_,tail,last⟩ := bindRun rest
    cases last
    have eff := ((step d).patternAt p t none).progress (b := true) head
    have ty := (Good.uncons valid).1.2
    obtain ⟨le,hm,_⟩ := (Index.step d).patternAt p t none ty Good.none (Index.Extent.refl _) state head
    obtain ⟨post,sites,keys⟩ := more tail hm (Bound.more le (Good.uncons valid).2) (eff.cur.trans unit)
    rw [Each]
    obtain ⟨site,key⟩ := ih head state ty unit post
    refine ⟨(eff.tables rfl).trans post,⟨site,?_⟩,fun ready => .cons (key ready) (keys ready)⟩
    intro _ _ eq; rw [head] at eq; cases eq; exact sites

private theorem namedPrefixes {k : Check.Ctor} {xs : Named} {acc last : Slots}
    (ih : AtDepth a d) (checks : (forIn xs acc (visitNamed d k)).run b = .ok (last,z))
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) k.fields)
    (unit : b.cur = a.unit) (later : Tables z a.st) :
    Tables b a.st ∧ Each d (Prefixes a d) b (namedSites k.fields xs) ∧
      (Ready a → FieldsKnown a (namedSites k.fields xs)) := by
  induction xs generalizing b acc with
  | nil => cases checks; exact ⟨later,True.intro,by intro _ _ mem; contradiction⟩
  | cons pair xs more =>
    obtain ⟨f,q⟩ := pair
    rw [List.forIn_cons] at checks
    obtain ⟨next,u,head,tail⟩ := bindRun checks
    unfold visitNamed at head
    dsimp only at head
    split at head
    · rename_i j index
      obtain ⟨field,_,direct,slot,read,_⟩ := fieldFound index
      split at head
      · contradiction
      simp only [read] at head
      have lifted : (do
          let sp ← Check.patternAt d (shorthand f q) field.ty none
          pure (ForInStep.yield (acc.set! j (some sp)))).run b = .ok (next,u) := by
        cases q <;> exact head
      obtain ⟨pat,m,checked,done⟩ := bindRun lifted
      cases done
      have names : namedSites k.fields ((f,q)::xs) =
          (shorthand f q,field.ty) :: namedSites k.fields xs := by simp [namedSites,direct]
      have eff := ((step d).patternAt _ _ _).progress (b := true) checked
      have ty := Good.field (Good.index valid field slot)
      obtain ⟨le,hm,_⟩ := (Index.step d).patternAt _ _ none ty Good.none (Index.Extent.refl _) state checked
      obtain ⟨post,sites,keys⟩ := more tail hm (Bound.more le valid) (eff.cur.trans unit)
      rw [names,Each]
      obtain ⟨site,key⟩ := ih checked state ty unit post
      refine ⟨(eff.tables rfl).trans post,⟨site,?_⟩,fun ready => .cons (key ready) (keys ready)⟩
      intro _ _ eq; rw [checked] at eq; cases eq; exact sites
    · contradiction

private theorem atCtor {i cs} {children : List Check.Field → List (Pattern × CTy)}
    (unit : b.cur = a.unit) (state : Index.State (Index.extent b) b)
    (valid : Good (Index.extent b) t) (reg : Registry a.st)
    (hit : (Check.resolveCtorAt d path (some t)).run b = .ok (some (t,i),m))
    (rows : (Check.variantCtors t).run m = .ok (cs,u))
    (sub : u.cur = a.unit → Index.State (Index.extent u) u →
      Good (Index.extent u) ((cs.getD [])[i]!).fields → Tables u a.st ∧
      Each d (Prefixes a d) u (children ((cs.getD [])[i]!).fields) ∧
      (Ready a → FieldsKnown a (children ((cs.getD [])[i]!).fields))) :
    (Prefix a d b path t ∧ WithFields d b path t fun y fs =>
      Each d (Prefixes a d) y (children fs)) ∧
    (Ready a → ∃ fs, BodyLimits.constructorFields a t path = some fs ∧ FieldsKnown a (children fs)) := by
  obtain ⟨le,hm,_⟩ := (Index.step d).resolveCtorAt path (some t) (Good.some valid)
    (Index.Extent.refl _) state hit
  obtain ⟨_,hu,values⟩ := Index.Safe.variantCtors t (Bound.more le valid) (Index.Extent.refl _) hm rows
  have payload : Good (Index.extent u) ((cs.getD [])[i]!).fields :=
    Good.fields (Good.bang (Good.getD values Good.nil) (Good.makeCtor Good.nil))
  have probe := rows
  rw [variantRun] at rows
  cases rows
  have eff := ((step d).resolveCtorAt path (some t)).progress (b := true) hit
  obtain ⟨post,sites,keys⟩ := sub (eff.cur.trans unit) hu payload
  have facts : Prefix a d b path t := by
    apply prefixOf unit ((eff.tables rfl).trans post) (allocated valid) reg
    intro _ _ _ _ _ _ eq; rw [hit] at eq; cases eq; exact post
  refine ⟨⟨facts,?_⟩,fun ready => ⟨_,(facts.table ready.1 ready.2 hit probe).2.1,keys ready⟩⟩
  · intro _ _ _ _ eq read
    rw [hit] at eq; cases eq
    rw [variantRun] at read; cases read; exact sites

private theorem structCases (later : Tables b a.st) (valid : Allocated b t) :
    (Check.structFields t).run b = .ok (none,b) ∨
    ((a.structFields t).isOk = true ∧ variants a.st t = none) := by
  cases t <;> try exact .inl rfl
  case def_ id =>
    have lt := valid id rfl
    simp only [Check.structFields,Check.defOf,StateT.run_bind,StateT.run_get,pure_bind,
      StateT.run_pure,Cx.structFields,variants,getElem!_def,later.rows id lt,
      Array.getElem?_eq_getElem lt]
    obtain ⟨_,kind⟩ := b.types[id]
    cases kind <;> simp <;> first | rfl | exact .inl rfl | exact .inr rfl


/-- The same ordered traversal justifies both the probes and every
payload lookup used to diagnose a failed pattern scan. -/
theorem orderedFacts (reg : Registry a.st)
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) t)
    (run : (Check.patternAt d q t none).run b = .ok (pat,z))
    (unit : b.cur = a.unit) (later : Tables z a.st) : Prefixes a d b q t ∧
      (a.unit < a.st.units.size ∧ a.st.opaqueTys = [] → PatternKnown a q t) := by
  suffices AtDepth a d from this run state valid unit later
  clear run unit later state valid
  induction d with
  | zero => intro b p t pat z checked _ _ _ _; rw [Check.patternAt.eq_def] at checked; contradiction
  | succ d ih =>
    intro b p t pat z checked start bounded cur after
    obtain ⟨k,s⟩ := p
    cases k <;> rw [Prefixes.eq_def]
    all_goals try exact ⟨True.intro,fun _ => PatternKnown.simple rfl⟩
    case path path =>
      refine ⟨?_,fun _ => PatternKnown.simple rfl⟩
      have before := ((step _).patternAt _ _ _).tables checked
      apply prefixOf cur (before.trans after) (allocated bounded) reg
      intro i u j x y whereAt hit
      exact (barePost checked whereAt hit).trans after
    case tuple ps =>
      suffices ∀ cs, t = .tuple cs → Each d (Prefixes a d) b (ps.zip cs) ∧
          (Ready a → FieldsKnown a (ps.zip cs)) from
        ⟨fun cs eq => (this cs eq).1,fun ready => PatternKnown.tuple fun cs eq => (this cs eq).2 ready⟩
      rintro cs rfl
      rw [Check.patternAt.eq_def] at checked
      simp only [Check.tupleTys?] at checked
      split at checked
      · contradiction
      obtain ⟨sub,m,checks,done⟩ := bindRun checked
      cases done
      exact (listed (qs := ps.zip cs) (pats := sub) ih checks start
        (Good.zip (Index.allList fun _ => trivial) (Good.tupleTy bounded)) cur after).2
    case positional path ps =>
      rw [Check.patternAt.eq_def] at checked
      obtain ⟨result,m,resolve,rest⟩ := bindRun checked
      obtain _ | ⟨vt,i⟩ := result
      · contradiction
      dsimp only at rest
      split at rest
      · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
      rename_i eq
      have sameTy : vt = t := by
        apply Classical.byContradiction; intro diff; exact eq (bne_iff_ne.mpr diff)
      subst vt
      obtain ⟨cs,u,ctors,fields⟩ := bindRun rest
      split at fields
      · contradiction
      obtain ⟨subs,w,checks,done⟩ := bindRun fields
      cases done
      have after : Tables w a.st := by
        refine Tables.trans ?_ after
        exact .same rfl rfl rfl rfl rfl rfl rfl
      obtain ⟨probes,keys⟩ := atCtor
          (children := fun fs => ps.zip (fs.map (·.ty))) cur start bounded reg resolve ctors (by
        intro localUnit hs payload
        rw [positionalChecks] at checks
        exact listed ih checks hs (Good.zip (Index.allList fun _ => trivial)
          (Good.listMap payload fun _ h => Good.field h)) localUnit after)
      refine ⟨probes,fun ready => ?_⟩
      obtain ⟨_,read,children⟩ := keys ready
      exact PatternKnown.positional read children
    case named path xs other =>
      have before := ((step _).patternAt _ _ _).tables checked
      rcases structCases (a := a) (before.trans after) (allocated bounded) with miss | ⟨row,absent⟩
      case inr =>
        refine ⟨fun present => False.elim (present absent),fun _ => PatternKnown.struct ?_ row⟩
        cases seen : BodyLimits.constructorFields a t path with
        | none => rfl
        | some => exact False.elim (namedVariant seen absent)
      rw [Check.patternAt.eq_def,StateT.run_bind,miss,BodyHistory.okBind] at checked
      obtain ⟨result,m,resolve,rest⟩ := bindRun checked
      obtain _ | ⟨vt,i⟩ := result
      · contradiction
      dsimp only at rest
      split at rest
      · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
      rename_i eq
      have sameTy : vt = t := by
        apply Classical.byContradiction; intro diff; exact eq (bne_iff_ne.mpr diff)
      subst vt
      obtain ⟨cs,u,ctors,fields⟩ := bindRun rest
      let k := (cs.getD [])[i]!
      obtain ⟨last,w,checks,done⟩ := bindRun fields
      have back : Tables w z := by
        repeat' first | split at done | contradiction | (cases done; exact .same rfl rfl rfl rfl rfl rfl rfl)
      have after := back.trans after
      obtain ⟨probes,keys⟩ := atCtor
          (children := fun fs => namedSites fs xs) cur start bounded reg resolve ctors (by
        intro localUnit hs payload
        exact namedPrefixes (k := k) (last := last) (xs := xs)
          (acc := k.fields.toArray.map fun _ => none) ih checks hs payload localUnit after)
      refine ⟨fun _ => ⟨miss,probes⟩,fun ready => ?_⟩
      obtain ⟨_,read,children⟩ := keys ready
      exact PatternKnown.named read children

/-- Only the nominal owner at a path needs a row. A tuple visits
each component and a constructor passes the checked payload to its
children, in source order. -/
theorem orderedPrefixes (reg : Registry a.st)
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) t)
    (run : (Check.patternAt d q t none).run b = .ok (pat,z))
    (unit : b.cur = a.unit) (later : Tables z a.st) : Prefixes a d b q t :=
  (orderedFacts reg state valid run unit later).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard
