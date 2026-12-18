import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatInstall

/-! F0019, #440. Reordered named payloads and shorthand use the
first matching field in declaration order. The checker visits them
in pattern order, using the state left by each previous binding. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open Guard

variable {c : Cx} {d : Nat} {b z : St} {k : Check.Ctor}

private theorem mappedIndex {fs : List Check.Field} {i j : Nat} {f : Ident} {a}
    (found : (fs.zipIdx i).find? (·.1.name == f.text) = some (a,j)) :
    ((fs.map c.patternField).zipIdx i).find? (·.1.1 == f.text) = some (c.patternField a,j) := by
  induction fs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons,List.zipIdx_cons,List.find?_cons,Cx.patternField] at found ⊢
    split at found
    · cases found; rfl
    · exact ih found

private theorem asPositional {fs : List Check.Field} {j : Nat} {f : Ident} {q a name}
    (found : fs.zipIdx.find? (·.1.name == f.text) = some (a,j)) :
    Probe.named name (fs.map c.patternField) (f,q) =
      Probe.positional ((shorthand f q,c.patternField a),j) := by
  unfold Probe.named
  dsimp only
  rw [mappedIndex found]
  cases q with
  | none => rfl
  | some p =>
    obtain ⟨kind,sp⟩ := p
    cases kind <;> try rfl
    case path path =>
      obtain ⟨_|⟨_,_|_⟩,_⟩ := path <;> rfl

theorem namedWrites {snapshot : St} {xs : Named} {acc last : Slots} {name values}
    (unit : c.unit < c.st.units.size)
    (checks : (forIn xs acc (visitNamed (d+2) k)).run b = .ok (last,z))
    (sites : Each (d+2) (Prefixes c (d+2)) b (namedSites k.fields xs))
    (picked : xs.mapM (Probe.named name (k.fields.map c.patternField)) = .ok values) :
    BodyExpr.FieldWrites k.fields (values.filterMap id) (withRoles snapshot b) (withRoles snapshot z) := by
  induction xs generalizing b acc values with
  | nil => cases checks; cases picked; exact .nil
  | cons pair xs ih =>
    obtain ⟨f,q⟩ := pair
    rw [List.forIn_cons] at checks
    obtain ⟨step,u,head,tail⟩ := bindRun checks
    unfold visitNamed at head
    dsimp only at head
    split at head
    · rename_i j index
      obtain ⟨field,found,direct,hit,read,_⟩ := fieldFound index
      split at head
      · contradiction
      simp only [read] at head
      have lifted : (do
          let sp ← Check.patternAt (d+2) (shorthand f q) field.ty none
          pure (ForInStep.yield (acc.set! j (some sp)))).run b = .ok (step,u) := by
        cases q <;> exact head
      obtain ⟨pat,m,checked,done⟩ := bindRun lifted
      cases done
      have names : namedSites k.fields ((f,q)::xs) =
          (shorthand f q,field.ty) :: namedSites k.fields xs := by
        simp [namedSites,direct]
      rw [names,Each] at sites
      rw [List.mapM_cons,asPositional found] at picked
      cases out : Probe.positional ((shorthand f q,c.patternField field),j) with
      | error => rw [out] at picked; contradiction
      | ok value =>
        rw [out] at picked
        cases rest : xs.mapM (Probe.named name (k.fields.map c.patternField)) with
        | error => rw [rest] at picked; contradiction
        | ok more =>
          rw [rest] at picked
          cases picked
          exact fieldStep unit hit sites.1 checked out (ih tail (sites.2 pat _ checked) rest)
    · contradiction

theorem namedChecked {path xs other sp ip n cs t binds}
    (names : ConstructorNames c.st t) (table : c.ctorInfo t = .ok cs)
    (member : (k.name,k.fields) ∈ cs) (known : c.flatCtor t path = true)
    (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    (run : (Check.patternAt (d+3) (.mk (.named path xs other) sp) t none).run b = .ok (ip,z))
    (sites : Prefixes c (d+3) b (.mk (.named path xs other) sp) t)
    (pick : patBinds k.name (k.fields.map c.patternField) (n+1)
      (.mk (.named path xs other) sp) = some (.ok binds)) :
    ∃ a, Sibling.locals a = Sibling.locals b ∧ BodyExpr.FieldWrites k.fields binds a z := by
  rw [patBinds] at pick
  dsimp only at pick
  cases tested : (path.segments.getLast?.map (·.text) == some k.name) with
  | false => simp only [tested,Bool.not_false,↓reduceIte] at pick; contradiction
  | true =>
    have selected := selectedFields names table member known tested
    rw [Prefixes] at sites
    obtain ⟨miss,first,more⟩ := sites (namedVariant selected)
    rw [Check.patternAt.eq_def,StateT.run_bind,miss,BodyHistory.okBind] at run
    obtain ⟨result,m,resolve,rest⟩ := bindRun run
    clear run
    obtain _ | ⟨vt,i⟩ := result
    · contradiction
    dsimp only at rest
    split at rest
    · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    rename_i ok
    have eq : vt = t := Classical.byContradiction fun ne => ok (bne_iff_ne.mpr ne)
    subst vt
    obtain ⟨ctors,a,rows,fields⟩ := bindRun rest
    let row := (ctors.getD [])[i]!
    obtain ⟨after,w,checks,last⟩ := bindRun fields
    have back : withRoles z w = z := by
      repeat' first | split at last | contradiction | (cases last; rfl)
    obtain ⟨lex,info⟩ := first.table unit clear resolve rows
    have same : k.fields = row.fields := Option.some.inj (selected.symm.trans info.1)
    simp only [tested,Bool.not_true,Bool.false_eq_true,↓reduceIte,same] at pick
    change some (do
      let bs ← xs.mapM (Probe.named k.name (row.fields.map c.patternField))
      pure (bs.filterMap id) : E (List (Nat × String))) = some (.ok binds) at pick
    cases result : xs.mapM (Probe.named k.name (row.fields.map c.patternField)) with
    | error => rw [result] at pick; cases pick
    | ok values =>
      rw [result] at pick
      cases pick
      rw [same]
      have writes := namedWrites (snapshot := z) (k := row) (last := after) (xs := xs)
        (acc := row.fields.toArray.map fun _ => none) unit checks (more resolve rows) result
      rw [back] at writes
      exact ⟨withRoles z a,show Sibling.locals a = Sibling.locals b by
        unfold Sibling.locals; rw [lex.locals],writes⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
