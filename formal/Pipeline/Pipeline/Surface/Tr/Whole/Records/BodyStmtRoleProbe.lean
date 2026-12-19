import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleSiblings
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatNamed

/-! F0019, #440. Successful flat probes rule out child constructors.
Only the final state is consulted when comparing path spans. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open MatchRhs

variable {c : Cx} {t : Check.Ty} {sp : Span} {i : Nat} {x : Ident}
  {ps : List _root_.Surface.Pattern} {fs : List Check.Field} {xs : Named}

/-- A flat probe rebuilds the path at the identifier span. Move the
miss back to the original path using two reads of the final state. -/
theorem singletonMiss (unit : c.unit < c.st.units.size)
    (miss : c.lookupCtor t ⟨[x],x.span⟩ = none) :
    c.lookupCtor t ⟨[x],sp⟩ = none := by
  rw [lookupAgreement c unit,resolved] at miss ⊢
  cases decl : variants (replay c) t with
  | none => rfl
  | some cs =>
    rw [decl] at miss
    cases hit : (Check.resolveCtor ⟨[x],sp⟩ (some t)).run (replay c) with
    | error => rfl
    | ok pair =>
      obtain ⟨_|r,m⟩ := pair
      · rfl
      have query : (bare ((checkDepth-1)+1) ⟨[x],sp⟩ t).run (replay c) = .ok (some r,m) := by
        rw [bare,StateT.run_bind,variantRun,decl,BodyHistory.okBind]
        change tryCatch ((Check.resolveCtor ⟨[x],sp⟩ (some t)).run (replay c))
          (fun _ => Except.ok (none,replay c)) = _
        rw [hit]; rfl
      have final : ShortTables c (replay c) t := ⟨rfl,rfl,replayVariants c t,rfl⟩
      have same := bareHit decl (final.singleton query).2
      rw [← Check.resolveCtor] at same
      rw [same] at miss
      exact miss

theorem probeChild {q : _root_.Surface.Pattern} {f : Check.Field} {value}
    (unit : c.unit < c.st.units.size)
    (picked : Probe.positional ((q,c.patternField f),i) = .ok value) :
    Simple q ∧ ∀ p s, q = .mk (.path p) s → c.lookupCtor f.ty p = none := by
  obtain ⟨kind,pos⟩ := q
  cases kind <;> try contradiction
  case wild => exact ⟨.wild,by intro _ _ h; cases h⟩
  case path path =>
    obtain ⟨_|⟨x,_|xs⟩,loc⟩ := path <;> try contradiction
    refine ⟨.path (Nat.le_refl 1),?_⟩
    rintro p s eq
    cases eq
    apply singletonMiss unit
    cases hit : c.lookupCtor f.ty ⟨[x],x.span⟩ with
    | none => rfl
    | some => simp [Probe.positional,Probe.bindField,Cx.patternField,hit] at picked; cases picked

private theorem probeAt {α β : Type} {items : List α} {values : List β}
    {test : α → E β} (picked : items.mapM test = .ok values) {item : α} (mem : item ∈ items) :
    ∃ value, test item = .ok value := by
  induction items generalizing values with
  | nil => contradiction
  | cons row items ih =>
    rw [List.mapM_cons] at picked
    simp only [Bind.bind,Except.bind] at picked
    split at picked <;> try contradiction
    rename_i v head
    split at picked <;> try contradiction
    rename_i vs tail
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨v,head⟩
    · exact ih tail rest

private theorem ofProbe {qs : List (_root_.Surface.Pattern × Check.Ty)}
    (unit : c.unit < c.st.units.size) (distinct : (probes qs).Nodup)
    (each : ∀ q t, (q,t) ∈ qs → ∃ f : Check.Field, ∃ i value, f.ty = t ∧
      Probe.positional ((q,c.patternField f),i) = .ok value) : Binders c qs := by
  refine ⟨?_,distinct,?_⟩
  · rintro ⟨q,t⟩ mem
    obtain ⟨_,_,_,_,probe⟩ := each q t mem
    exact (probeChild unit probe).1
  · intro p s t mem
    obtain ⟨_,_,_,rfl,probe⟩ := each _ _ mem
    exact (probeChild unit probe).2 p s rfl

theorem positionalProbes {values} (unit : c.unit < c.st.units.size)
    (distinct : (probes (ps.zip (fs.map (·.ty)))).Nodup)
    (picked : ((ps.zip (fs.map c.patternField)).zipIdx).mapM Probe.positional = .ok values) :
    Binders c (ps.zip (fs.map (·.ty))) := by
  apply ofProbe unit distinct
  intro q t mem
  obtain ⟨j,atRow⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨atPattern,atType⟩ := List.getElem?_zip_eq_some.mp atRow
  rw [List.getElem?_map] at atType
  obtain ⟨f,atField,rfl⟩ := Option.map_eq_some_iff.mp atType
  have row : ((q,c.patternField f),j) ∈ (ps.zip (fs.map c.patternField)).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr
      ⟨atPattern,by simp [atField]⟩)
  obtain ⟨value,out⟩ := probeAt picked row
  exact ⟨f,j,value,rfl,out⟩

theorem namedProbes {name values} (unit : c.unit < c.st.units.size)
    (distinct : (probes (namedSites fs xs)).Nodup)
    (picked : xs.mapM (Probe.named name (fs.map c.patternField)) = .ok values) :
    Binders c (namedSites fs xs) := by
  apply ofProbe unit distinct
  intro q t mem
  obtain ⟨⟨x,v⟩,source,site⟩ := List.mem_filterMap.mp mem
  obtain ⟨value,out⟩ := probeAt picked source
  cases field : fs.find? (·.name == x.text) with
  | none => simp [field] at site
  | some f =>
    simp [field] at site
    obtain ⟨rfl,rfl⟩ := site
    have mapped : (fs.zipIdx.find? (·.1.name == x.text)).map Prod.fst = some f := by
      have hit : (fs.zipIdx.map Prod.fst).find? (·.name == x.text) = some f := by
        simpa using field
      rw [List.find?_map] at hit
      exact hit
    obtain ⟨⟨a,j⟩,found,eq⟩ := Option.map_eq_some_iff.mp mapped
    change a = f at eq
    subst a
    rw [asPositional found] at out
    exact ⟨f,j,value,rfl,out⟩

variable {p : _root_.Surface.Path} {name : String} {n : Nat} {binds : List (Nat × String)}

private theorem positionalResults
    (pick : patBinds name (fs.map c.patternField) (n+1) (.mk (.positional p ps) sp) =
      some (.ok binds)) :
    ∃ values, ((ps.zip (fs.map c.patternField)).zipIdx).mapM Probe.positional = .ok values ∧
      values.filterMap id = binds ∧ ps.length = fs.length := by
  rw [patBinds] at pick
  dsimp only at pick
  split at pick
  · contradiction
  by_cases length : ps.length = (fs.map c.patternField).length
  · simp only [length,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at pick
    change some (do
      let bs ← ((ps.zip (fs.map c.patternField)).zipIdx).mapM Probe.positional
      pure (bs.filterMap id) : E (List (Nat × String))) = some (.ok binds) at pick
    cases result : ((ps.zip (fs.map c.patternField)).zipIdx).mapM Probe.positional with
    | error => rw [result] at pick; cases pick
    | ok bs => rw [result] at pick; cases pick; exact ⟨bs,rfl,rfl,by simpa using length⟩
  · simp only [bne_iff_ne.mpr length,↓reduceIte] at pick
    cases pick

theorem positionalPick (unit : c.unit < c.st.units.size)
    (distinct : (probes (ps.zip (fs.map (·.ty)))).Nodup)
    (pick : patBinds name (fs.map c.patternField) (n+1) (.mk (.positional p ps) sp) =
      some (.ok binds)) : Binders c (ps.zip (fs.map (·.ty))) := by
  obtain ⟨_,out,_⟩ := positionalResults pick
  exact positionalProbes unit distinct out

private theorem namedResults {other : Bool}
    (pick : patBinds name (fs.map c.patternField) (n+1) (.mk (.named p xs other) sp) =
      some (.ok binds)) :
    ∃ values, xs.mapM (Probe.named name (fs.map c.patternField)) = .ok values ∧
      values.filterMap id = binds := by
  rw [patBinds] at pick
  dsimp only at pick
  split at pick
  · contradiction
  change some (do
    let bs ← xs.mapM (Probe.named name (fs.map c.patternField))
    pure (bs.filterMap id) : E (List (Nat × String))) = some (.ok binds) at pick
  cases result : xs.mapM (Probe.named name (fs.map c.patternField)) with
  | error => rw [result] at pick; cases pick
  | ok bs => rw [result] at pick; cases pick; exact ⟨bs,rfl,rfl⟩

theorem namedPick {other : Bool} (unit : c.unit < c.st.units.size)
    (distinct : (probes (namedSites fs xs)).Nodup)
    (pick : patBinds name (fs.map c.patternField) (n+1) (.mk (.named p xs other) sp) =
      some (.ok binds)) : Binders c (namedSites fs xs) := by
  obtain ⟨_,out,_⟩ := namedResults pick
  exact namedProbes unit distinct out

variable {b m z snapshot : Check.St} {d : Nat} {pos : Span} {pat : Check.IPat}

/-- Recover the actual lexical push, keeping the input observation
table until the checker performs its own binding write. -/
theorem Window.push
    (window : Window c (d+2) b (.mk (.path ⟨[x],pos⟩) sp) t)
    (run : (Check.patternAt (d+2) (.mk (.path ⟨[x],pos⟩) sp) t none).run b = .ok (pat,z))
    (ok : BodyLimits.replayPattern c (n+1) t (.mk (.path ⟨[x],pos⟩) sp) = none)
    (miss : c.lookupCtor t ⟨[x],pos⟩ = none) :
    z = BodyBindings.push { b with patternRoles := b.observePattern sp t .binding }
      ⟨.source x.text,t,.none⟩ := by
  obtain ⟨rfl,_⟩ := window.binding run ok miss
  obtain ⟨role,probe,_,result⟩ := shortWrite window.1 run
  cases role with
  | ctor => contradiction
  | binding =>
    rw [Check.patternAt.eq_def] at run
    obtain ⟨_,_,read,flow⟩ := BodyHistory.bindRun run
    dsimp only at flow
    rw [probeThen] at flow
    obtain ⟨opt,u,found,rest⟩ := BodyHistory.bindRun flow
    have query : (bare (d+1) ⟨[x],pos⟩ t).run b = .ok (opt,u) := by
      rw [bare,StateT.run_bind,read]
      exact found
    rw [query] at probe
    cases probe
    obtain ⟨_,_,get,rest⟩ := BodyHistory.bindRun rest
    cases get
    split at rest
    · obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun rest; contradiction
    cases rest
    simp only [Check.pathText,List.map_cons,List.map_nil,String.intercalate_singleton]
    rfl

theorem Window.fieldStep {q : _root_.Surface.Pattern} {f : Check.Field} {value}
    {values : List (Option (Nat × String))}
    (window : Window c (d+2) b q f.ty)
    (unit : c.unit < c.st.units.size) (index : fs[i]? = some f)
    (head : (Check.patternAt (d+2) q f.ty none).run b = .ok (pat,m))
    (ok : BodyLimits.replayPattern c (n+1) f.ty q = none)
    (out : Probe.positional ((q,c.patternField f),i) = .ok value)
    (after : BodyExpr.FieldWrites fs (values.filterMap id) (withRoles snapshot m) (withRoles snapshot z)) :
    BodyExpr.FieldWrites fs ((value :: values).filterMap id)
      (withRoles snapshot b) (withRoles snapshot z) := by
  obtain ⟨kind,sp⟩ := q
  cases kind <;> try contradiction
  case wild =>
    cases out
    rw [Check.patternAt.eq_def] at head
    cases head
    exact after
  case path path =>
    obtain ⟨_|⟨x,_|xs⟩,pos⟩ := path <;> try contradiction
    have miss := (probeChild unit out).2 _ _ rfl
    have eq := window.push head ok miss
    subst m
    cases hit : c.lookupCtor f.ty ⟨[x],x.span⟩ with
    | some => simp [Probe.positional,Probe.bindField,Cx.patternField,hit] at out; cases out
    | none =>
      simp [Probe.positional,Probe.bindField,Cx.patternField,hit] at out
      cases out
      exact .cons index after

/-- Indices refer to declaration order. The list itself stays in
source order, including wildcard visits with no lexical write. -/
private inductive Projection (c : Cx) (fs : List Check.Field) :
    List (_root_.Surface.Pattern × Check.Ty) → List (Option (Nat × String)) → Prop
  | nil : Projection c fs [] []
  | cons {f : Check.Field} {j : Nat} {q : _root_.Surface.Pattern} {value qs values}
      (index : fs[j]? = some f)
      (out : Probe.positional ((q,c.patternField f),j) = .ok value)
      (tail : Projection c fs qs values) :
      Projection c fs ((q,f.ty)::qs) (value::values)

private theorem Projection.writes {qs values pats}
    (proj : Projection c fs qs values) (unit : c.unit < c.st.units.size)
    (checks : (checkList (d+2) qs).run b = .ok (pats,z))
    (windows : Each (d+2) (Window c (d+2)) b qs)
    (replayed : Children c (n+1) qs) :
    BodyExpr.FieldWrites fs (values.filterMap id) (withRoles snapshot b) (withRoles snapshot z) := by
  unfold checkList at checks
  induction proj generalizing b pats with
  | nil => cases checks; exact .nil
  | cons index out _ ih =>
    rw [List.mapM_cons] at checks
    obtain ⟨pat,m,head,rest⟩ := BodyHistory.bindRun checks
    obtain ⟨_,_,tail,last⟩ := BodyHistory.bindRun rest
    cases last
    rw [Each] at windows
    exact Window.fieldStep windows.1 unit index head (replayed _ _ (.head _)) out
      (ih tail (windows.2 pat m head) (fun q t mem => replayed q t (.tail _ mem)))

private theorem positionalProjection {all : List Check.Field} {values}
    (cursor : ∀ j f, fs[j]? = some f → all[i+j]? = some f)
    (picked : ((ps.zip (fs.map c.patternField)).zipIdx i).mapM Probe.positional = .ok values) :
    Projection c all (ps.zip (fs.map (·.ty))) values := by
  induction ps generalizing fs i values with
  | nil => cases picked; exact .nil
  | cons q ps ih =>
    cases fs with
    | nil =>
      simp only [List.map_nil,List.zip_nil_right] at picked ⊢
      cases picked
      exact .nil
    | cons f fs =>
      simp only [List.map_cons,List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons,
        Bind.bind,Except.bind] at picked ⊢
      split at picked <;> try contradiction
      rename_i v head
      split at picked <;> try contradiction
      rename_i vs tail
      cases picked
      refine .cons (cursor 0 f rfl) head (ih ?_ tail)
      intro j g hit
      rw [show i+1+j = i+(j+1) by omega]
      exact cursor (j+1) g hit

private theorem namedProjection {values}
    (picked : xs.mapM (Probe.named name (fs.map c.patternField)) = .ok values) :
    Projection c fs (namedSites fs xs) values := by
  induction xs generalizing values with
  | nil => cases picked; exact .nil
  | cons pair xs ih =>
    obtain ⟨x,q⟩ := pair
    simp only [List.mapM_cons,Bind.bind,Except.bind] at picked
    split at picked <;> try contradiction
    rename_i v head
    split at picked <;> try contradiction
    rename_i vs tail
    cases picked
    cases index : fs.findIdx? (·.name == x.text) with
    | none =>
      have noField : (fs.map c.patternField).findIdx? (·.1 == x.text) = none := by
        simpa [List.findIdx?_map,Cx.patternField,Function.comp_def] using index
      rw [List.findIdx?_eq_fst_find?_zipIdx] at noField
      simp only [Option.map_eq_none_iff] at noField
      simp [Probe.named,noField] at head
    | some j =>
      obtain ⟨f,found,direct,hit,_⟩ := fieldFound index
      rw [asPositional found] at head
      have sites : namedSites fs ((x,q)::xs) = (shorthand x q,f.ty) :: namedSites fs xs := by
        simp [namedSites,direct]
      rw [sites]
      exact .cons hit head (ih tail)

theorem Window.positionalWrites {pats depth}
    (unit : c.unit < c.st.units.size)
    (checks : (checkList (d+2) (ps.zip (fs.map (·.ty)))).run b = .ok (pats,z))
    (windows : Each (d+2) (Window c (d+2)) b (ps.zip (fs.map (·.ty))))
    (replayed : Children c (n+1) (ps.zip (fs.map (·.ty))))
    (pick : patBinds name (fs.map c.patternField) (depth+1) (.mk (.positional p ps) sp) =
      some (.ok binds)) :
    BodyExpr.FieldWrites fs binds (withRoles snapshot b) (withRoles snapshot z) := by
  obtain ⟨_,out,rfl,_⟩ := positionalResults pick
  have proj := positionalProjection (all := fs) (fun j f h => by simpa using h) out
  exact proj.writes unit checks windows replayed

theorem Window.namedWrites {pats depth other}
    (unit : c.unit < c.st.units.size)
    (checks : (checkList (d+2) (namedSites fs xs)).run b = .ok (pats,z))
    (windows : Each (d+2) (Window c (d+2)) b (namedSites fs xs))
    (replayed : Children c (n+1) (namedSites fs xs))
    (pick : patBinds name (fs.map c.patternField) (depth+1) (.mk (.named p xs other) sp) =
      some (.ok binds)) :
    BodyExpr.FieldWrites fs binds (withRoles snapshot b) (withRoles snapshot z) := by
  obtain ⟨_,out,rfl⟩ := namedResults pick
  exact (namedProjection out).writes unit checks windows replayed

/-- Recover the writes in the selected temporary scope. Resolution
preserves its empty local scope and the parent changes only the role
table after its last child. -/
theorem observedExports {k : PatternKind} {u v : Check.St} {qs pats}
    (run : (Check.patternAt (d+3) (.mk k sp) t none).run b = .ok (pat,z))
    (hit : (Check.resolveCtorAt (d+2) p (some t)).run b = .ok (some (t,i),u))
    (checks : (checkList (d+2) qs).run u = .ok (pats,v))
    (write : z = { v with patternRoles := v.observePattern sp t (.ctor t i) })
    (empty : Sibling.locals b = [])
    (sites : Binders c qs) (apart : sp ∉ probes qs)
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : ∀ s ∈ sp :: probes qs, Interval c s (BodyEntry.recordingStart c.st) u)
    (after : ∀ s ∈ sp :: probes qs, Interval c s z c.st)
    (replay : read c sp = some (t,.ctor t i) → Children c (n+1) qs)
    (install : Each (d+2) (Window c (d+2)) u qs → Children c (n+1) qs →
      BodyExpr.FieldWrites fs binds (withRoles z u) (withRoles z v)) :
    ∃ s, Sibling.locals s = [] ∧ BodyExpr.FieldWrites fs binds s z := by
  obtain ⟨start,windows⟩ := payloadWindows hit checks write sites apart active unit owner before after
  have seen := writtenRole run write active unit owner start (after sp (.head _))
  have blank : Sibling.locals (withRoles z u) = [] := by
    change Sibling.locals u = []
    unfold Sibling.locals
    rw [(resolvedScope hit).locals]
    exact empty
  have writes := install windows (replay seen)
  have finish : withRoles z v = z := by rw [write]
  rw [finish] at writes
  exact ⟨_,blank,writes⟩

/-- Flat positional dispatch checks the entire source arity, so the
shape of every child is already known before identifying its type. -/
theorem positionalShape {us : List Check.Ty} (unit : c.unit < c.st.units.size)
    (pick : patBinds name (fs.map c.patternField) (n+1) (.mk (.positional p ps) sp) =
      some (.ok binds)) :
    ∀ row ∈ ps.zip us, Simple row.1 := by
  obtain ⟨_,out,_,length⟩ := positionalResults pick
  rintro ⟨q,t⟩ mem
  obtain ⟨j,atRow⟩ := List.mem_iff_getElem?.mp mem
  have atPattern := (List.getElem?_zip_eq_some.mp atRow).1
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp atPattern
  have bound : j < fs.length := by simpa [length] using lt
  have row : ((ps[j],c.patternField fs[j]),j) ∈ (ps.zip (fs.map c.patternField)).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr
      ⟨List.getElem?_eq_getElem lt,by simp [List.getElem?_eq_getElem bound]⟩)
  obtain ⟨_,probe⟩ := probeAt out row
  exact (probeChild unit probe).1

/-- A successful named probe covers even a wildcard field. Its
source shape also applies when the checker read an earlier payload. -/
theorem namedShape {other} {earlier : List Check.Field}
    (pick : patBinds name (fs.map c.patternField) (n+1) (.mk (.named p xs other) sp) =
      some (.ok binds)) :
    ∀ row ∈ namedSites earlier xs, Simple row.1 := by
  obtain ⟨_,out,_⟩ := namedResults pick
  rintro ⟨q,t⟩ mem
  obtain ⟨⟨x,v⟩,source,site⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,probe⟩ := probeAt out source
  cases field : earlier.find? (·.name == x.text) with
  | none => simp [field] at site
  | some f =>
    simp [field] at site
    obtain ⟨rfl,rfl⟩ := site
    unfold Probe.named at probe
    dsimp only at probe
    split at probe <;> try contradiction
    cases v with
    | none => exact .path (Nat.le_refl 1)
    | some q =>
      obtain ⟨kind,sp⟩ := q
      cases kind <;> try contradiction
      case wild => exact .wild
      case path path =>
        obtain ⟨_|⟨x,_|xs⟩,loc⟩ := path <;> try contradiction
        exact .path (Nat.le_refl 1)

/-- Identify the parent before comparing payload types. For this step
only the child shapes and separation from the parent are relevant. -/
theorem parentRead {k : PatternKind} {u v : Check.St} {qs pats}
    (run : (Check.patternAt (d+3) (.mk k sp) t none).run b = .ok (pat,z))
    (checks : (checkList (d+2) qs).run u = .ok (pats,v))
    (write : z = { v with patternRoles := v.observePattern sp t (.ctor t i) })
    (simple : ∀ row ∈ qs, Simple row.1) (apart : sp ∉ probes qs)
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : Interval c sp (BodyEntry.recordingStart c.st) u)
    (after : Interval c sp z c.st) :
    read c sp = some (t,.ctor t i) :=
  writtenRole run write active unit owner (.seq before (siblings checks simple apart)) after

theorem pickedFields {k : Check.Ctor} {cs} {u : Check.St}
    (names : ConstructorNames c.st t) (table : c.ctorInfo t = .ok cs)
    (member : (k.name,k.fields) ∈ cs) (known : c.flatCtor t p = true)
    (tested : (p.segments.getLast?.map (·.text) == some k.name) = true)
    (payload : ∀ label fields, c.lookupCtor t p = some (i,label,fields) →
      fields = selectedFields u t i)
    (found : c.lookupCtor t p = some (i,name,fs)) :
    k.fields = selectedFields u t i := by
  have chosen := MatchRhs.selectedFields names table member known tested
  rw [BodyLimits.constructorFields,found] at chosen
  exact (Option.some.inj chosen).symm.trans (payload _ _ found)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
