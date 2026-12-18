import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatField

/-! F0019, #440. The checker may visit a payload inside a temporary
alternative scope. Reinstall exactly its source writes on the arm entry. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open Sibling

variable {b s u z : St} {fs : List Check.Field} {binds : List (Nat × String)}
  {c : Cx} {t : Check.Ty} {k : Check.Ctor} {d : Nat}

private theorem pushed (b : St) (x : String) (t : Check.Ty) :
    let a := BodyBindings.push b ⟨.source x,t,.none⟩
    locals a = (x,t,.none) :: locals b ∧ a.body.scopes.tail = b.body.scopes.tail := by
  simp only [BodyBindings.push,locals]
  cases b.body.scopes <;> exact ⟨rfl,rfl⟩

private theorem reinstall (writes : BodyExpr.FieldWrites fs binds s u)
    (same : locals b = locals s) :
    ∃ m, BodyExpr.FieldWrites fs binds b m ∧ locals m = locals u ∧
      header m = header b ∧ m.body.scopes.tail = b.body.scopes.tail := by
  induction writes generalizing b with
  | nil => exact ⟨b,.nil,same,rfl,rfl⟩
  | @cons i x f s z binds hit _ ih =>
    have front := pushed b x f.ty
    have matchHead := front.1.trans ((congrArg (List.cons (x,f.ty,.none)) same).trans
      (pushed s x f.ty).1.symm)
    obtain ⟨m,more,top,home,tail⟩ := ih matchHead
    exact ⟨m,.cons hit more,top,home,tail.trans front.2⟩

theorem payloadExports {p ip}
    (run : (Check.patternAt d p t none).run b = .ok (ip,z))
    (empty : locals b = []) (blank : locals s = [])
    (writes : BodyExpr.FieldWrites fs binds s u) (agree : Agrees u z) :
    ∃ m, BodyExpr.FieldWrites fs binds b m ∧ BodyExpr.Exports m z := by
  obtain ⟨m,installed,top,home,tail⟩ := reinstall writes (empty.trans blank.symm)
  have frame := patternFrame run
  refine ⟨m,installed,exportsOf (home.trans frame.1.symm) ?_ (tail.trans frame.2.symm)⟩
  intro x
  rw [top]
  exact agree x

/-- A flat dispatch compares names, while the checker returns an index.
For a nominal scrutinee the committed row must have distinct tags. -/
def ConstructorNames (st : St) (t : Check.Ty) : Prop :=
  ∀ {i name cs}, t = .def_ i → st.types[i]? = some ⟨name,.variant cs⟩ →
    (cs.map Check.Ctor.name).Nodup

private theorem distinct {cs} (names : ConstructorNames c.st t)
    (table : c.ctorInfo t = .ok cs) : (cs.map Prod.fst).Nodup := by
  cases t <;> rw [Cx.ctorInfo] at table <;> try contradiction
  case option =>
    cases table
    simp
  case def_ i =>
    cases h : c.st.types[i]? with
    | none => rw [h] at table; contradiction
    | some decl =>
      obtain ⟨name,kind⟩ := decl
      rw [h] at table
      cases kind <;> try contradiction
      cases table
      simpa only [List.map_map,Function.comp_def] using names rfl h

private theorem sameFields {cs : List (String × List Check.Field)} {name xs ys}
    (unique : (cs.map Prod.fst).Nodup) (x : (name,xs) ∈ cs) (y : (name,ys) ∈ cs) :
    xs = ys := by
  induction cs with
  | nil => contradiction
  | cons row cs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp x with rfl | left <;> rcases List.mem_cons.mp y with eq | right
    · exact (Prod.mk.inj eq).2.symm
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,right,rfl⟩))
    · subst row; exact False.elim (unique.1 (List.mem_map.mpr ⟨_,left,rfl⟩))
    · exact ih unique.2 left right

theorem selectedFields {path : _root_.Surface.Path} {cs}
    (names : ConstructorNames c.st t) (table : c.ctorInfo t = .ok cs)
    (member : (k.name,k.fields) ∈ cs) (known : c.flatCtor t path = true)
    (tested : (path.segments.getLast?.map (·.text) == some k.name) = true) :
    BodyLimits.constructorFields c t path = some k.fields := by
  unfold Cx.flatCtor at known
  split at known <;> try contradiction
  rename_i idx name fields hit
  have eq : name = k.name := by
    cases last : path.segments.getLast? <;> simp [last] at known tested
    exact known.symm.trans tested
  subst name
  obtain ⟨rows,read,atIndex⟩ := Guard.lookupIndex hit
  cases Except.ok.inj (read.symm.trans table)
  have same := sameFields (distinct names table) (List.mem_of_getElem? atIndex) member
  rw [BodyLimits.constructorFields,hit,same]
  rfl

theorem positionalChecked {path ps sp ip n cs}
    (names : ConstructorNames c.st t) (table : c.ctorInfo t = .ok cs)
    (member : (k.name,k.fields) ∈ cs) (known : c.flatCtor t path = true)
    (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    (run : (Check.patternAt (d+3) (.mk (.positional path ps) sp) t none).run s = .ok (ip,u))
    (sites : Guard.Prefixes c (d+3) s (.mk (.positional path ps) sp) t)
    (pick : patBinds k.name (k.fields.map c.patternField) (n+1)
      (.mk (.positional path ps) sp) = some (.ok binds)) :
    ∃ a, locals a = locals s ∧ BodyExpr.FieldWrites k.fields binds a u := by
  have tested : (path.segments.getLast?.map (·.text) == some k.name) = true := by
    rw [patBinds] at pick
    dsimp only at pick
    cases tested : (path.segments.getLast?.map (·.text) == some k.name) with
    | false => simp only [tested,Bool.not_false,↓reduceIte] at pick; contradiction
    | true => rfl
  have selected := selectedFields names table member known tested
  rw [Guard.Prefixes] at sites
  rw [Check.patternAt.eq_def] at run
  obtain ⟨opt,m,resolve,rest⟩ := bindRun run
  clear run
  obtain _ | ⟨vt,i⟩ := opt
  · contradiction
  dsimp only at rest
  split at rest
  · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
  rename_i ok
  have eq : vt = t := Classical.byContradiction fun ne => ok (bne_iff_ne.mpr ne)
  subst vt
  obtain ⟨ctors,a,rows,checks⟩ := bindRun rest
  split at checks
  · contradiction
  obtain ⟨_,w,fields,last⟩ := bindRun checks
  cases last
  obtain ⟨lex,info⟩ := sites.1.table unit clear resolve rows
  have same := Option.some.inj (selected.symm.trans info.1)
  rw [same] at pick ⊢
  let recorded := { w with patternRoles := w.observePattern sp t (.ctor t i) }
  exact ⟨withRoles recorded a,show locals a = locals s by unfold locals; rw [lex.locals],
    positionalAt (snapshot := recorded) unit (sites.2 resolve rows) fields pick⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
