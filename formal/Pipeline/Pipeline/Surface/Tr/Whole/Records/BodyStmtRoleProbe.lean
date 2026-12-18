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

theorem positionalPick (unit : c.unit < c.st.units.size)
    (distinct : (probes (ps.zip (fs.map (·.ty)))).Nodup)
    (pick : patBinds name (fs.map c.patternField) (n+1) (.mk (.positional p ps) sp) =
      some (.ok binds)) : Binders c (ps.zip (fs.map (·.ty))) := by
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
    | ok bs => exact positionalProbes unit distinct result
  · simp only [bne_iff_ne.mpr length,↓reduceIte] at pick
    cases pick

theorem namedPick {other : Bool} (unit : c.unit < c.st.units.size)
    (distinct : (probes (namedSites fs xs)).Nodup)
    (pick : patBinds name (fs.map c.patternField) (n+1) (.mk (.named p xs other) sp) =
      some (.ok binds)) : Binders c (namedSites fs xs) := by
  rw [patBinds] at pick
  dsimp only at pick
  split at pick
  · contradiction
  change some (do
    let bs ← xs.mapM (Probe.named name (fs.map c.patternField))
    pure (bs.filterMap id) : E (List (Nat × String))) = some (.ok binds) at pick
  cases result : xs.mapM (Probe.named name (fs.map c.patternField)) with
  | error => rw [result] at pick; cases pick
  | ok bs => exact namedProbes unit distinct result

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
