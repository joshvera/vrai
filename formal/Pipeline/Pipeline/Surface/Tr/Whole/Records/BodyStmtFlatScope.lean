import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatInstall
import Pipeline.Surface.Tr.Whole.Records.BodyExprPattern

/-! F0019, #440. Follow the flat probe down to the selected alternative
and relate its temporary checker scope to the exported arm scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open Sibling

variable {c : Cx} {t : Check.Ty} {d n : Nat} {p : _root_.Surface.Pattern}
  {b z : St} {binds : List (Nat × String)} {k : Check.Ctor}

/-- Keep the depth of the successful probe. The caller can pay
for a constructor and its immediate field probes even at the last leaf. -/
theorem flatRoute {name fields}
    (flat : flatPattern c t p = true)
    (hit : patBinds name fields n p = some (.ok binds)) :
    ∃ leaf i, Route leaf i n p ∧ (∀ ps sp, leaf ≠ _root_.Surface.Pattern.mk (.or ps) sp) ∧
      flatPattern c t leaf = true ∧ patBinds name fields (i+1) leaf = some (.ok binds) := by
  induction n generalizing p with
  | zero => rw [patBinds] at hit; cases hit
  | succ n ih =>
    by_cases group : ∃ ps sp, p = _root_.Surface.Pattern.mk (.or ps) sp
    · obtain ⟨ps,sp,rfl⟩ := group
      rw [flatPattern] at flat
      rw [patBinds] at hit
      obtain ⟨pre,q,rest,rfl,found,skipped⟩ := List.findSome?_eq_some_iff.mp hit
      have member : q ∈ pre ++ q :: rest := by simp
      have known : flatPattern c t q = true := by
        clear hit found member skipped
        induction pre with
        | nil => rw [List.nil_append,flatAlts,Bool.and_eq_true] at flat; exact flat.1
        | cons x xs rec =>
          rw [List.cons_append,flatAlts,Bool.and_eq_true] at flat
          exact rec flat.2
      obtain ⟨leaf,i,path,ok⟩ := ih known found
      exact ⟨leaf,i,.expand member path,ok⟩
    exact ⟨p,n,.here,fun ps sp eq => group ⟨ps,sp,eq⟩,flat,hit⟩

theorem noBinding {path sp ip}
    (known : c.flatCtor t path = true)
    (run : (Check.patternAt (d+2) (.mk (.path path) sp) t none).run b = .ok (ip,z))
    (sites : Guard.Prefixes c (d+2) b (.mk (.path path) sp) t)
    (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = []) :
    locals z = locals b := by
  rw [Guard.Prefixes] at sites
  have look := sites.path (sp := sp) unit clear
  rw [Guard.Lookups] at look
  rw [Check.patternAt.eq_def] at run
  obtain ⟨_,_,read,flow⟩ := bindRun run
  dsimp only at flow
  rw [Guard.probeThen] at flow
  obtain ⟨opt,m,probe,rest⟩ := bindRun flow
  have resolve : (Guard.bare (d+1) path t).run b = .ok (opt,m) := by
    rw [Guard.bare,StateT.run_bind,read]
    exact probe
  cases opt with
  | none =>
    obtain ⟨_,_,get,rest⟩ := bindRun rest
    cases get
    split at rest
    · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    rename_i short
    have one : path.segments.length ≤ 1 := by
      apply Classical.byContradiction
      intro high
      have gt : path.segments.length > 1 := by omega
      simp [gt] at short
    have miss := (look.1 one resolve).2
    unfold Cx.flatCtor at known
    split at known <;> try contradiction
    rename_i hit
    unfold ctorOf at miss
    rw [hit] at miss
    simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at miss
    split at miss <;> cases miss
  | some pair =>
    obtain ⟨vt,i⟩ := pair
    obtain ⟨_,_,table,after⟩ := bindRun rest
    split at after
    · obtain ⟨_,_,_,bad⟩ := bindRun after; contradiction
    rename_i good
    have eq : vt = t := Classical.byContradiction fun diff =>
      good (Bool.or_eq_true_iff.mpr (.inr (bne_iff_ne.mpr diff)))
    subst vt
    have same := (look.2 resolve table).1.locals
    split at after <;> try contradiction
    cases after
    unfold locals
    rw [same]

/-- Only named payloads still require an ordered list of writes.
The shared arm frame is derived for either payload spelling. -/
def NamedWrites (c : Cx) (t : Check.Ty) (k : Check.Ctor) (binds : List (Nat × String))
    (p : _root_.Surface.Pattern) (n : Nat) : Prop :=
  ∀ {path xs other sp i j s ip u},
    let leaf := _root_.Surface.Pattern.mk (.named path xs other) sp
    Route leaf i n p → flatPattern c t leaf = true →
    patBinds k.name (k.fields.map c.patternField) (i+1) leaf = some (.ok binds) →
    i+3 ≤ j → locals s = [] →
    (Check.patternAt j leaf t none).run s = .ok (ip,u) →
    Guard.Prefixes c j s leaf t →
    ∃ a, locals a = locals s ∧ BodyExpr.FieldWrites k.fields binds a u

theorem flatWrites {ip} (flat : flatPattern c t p = true)
    (hit : patBinds k.name (k.fields.map c.patternField) n p = some (.ok binds))
    (run : (Check.patternAt d p t none).run b = .ok (ip,z))
    (room : n+2 ≤ d) (empty : locals b = [])
    (valid : Index.State (Index.extent b) b) (typed : Index.Good (Index.extent b) t)
    (home : b.cur = c.unit) (later : Pass.Tables z c.st) (registry : Guard.Registry c.st)
    (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    {cs} (names : ConstructorNames c.st t) (table : c.ctorInfo t = .ok cs)
    (member : (k.name,k.fields) ∈ cs) (payload : NamedWrites c t k binds p n) :
    ∃ m, BodyExpr.FieldWrites k.fields binds b m ∧ BodyExpr.Exports m z := by
  obtain ⟨leaf,i,route,single,known,pick⟩ := flatRoute flat hit
  obtain ⟨j,s,v,u,depth,start,free,check,state,ty,post,agree⟩ :=
    route.visit empty run room valid typed later
  have cur : s.cur = b.cur := congrArg Prod.fst start
  have sites := Guard.orderedPrefixes (a := c) registry state ty check (cur.trans home) post
  have nothing (same : locals u = locals s) : BodyExpr.Exports b z := by
    have frame := patternFrame run
    refine exportsOf frame.1.symm (Agrees.trans ?_ agree) frame.2.symm
    intro x
    rw [empty,same,free]
  obtain ⟨kind,sp⟩ := leaf
  cases kind
  case positional =>
    rw [flatPattern] at known
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
    rw [Nat.add_comm 3] at check sites
    obtain ⟨_,same,writes⟩ := positionalChecked names table member known unit clear check sites pick
    exact payloadExports run empty (same.trans free) writes agree
  case named =>
    obtain ⟨_,same,writes⟩ := payload route known pick depth free check sites
    exact payloadExports run empty (same.trans free) writes agree
  case or => exact False.elim (single _ _ rfl)
  case wild =>
    rw [patBinds] at pick
    cases pick
    cases j with
    | zero => omega
    | succ j =>
      rw [Check.patternAt.eq_def] at check
      cases check
      exact ⟨b,.nil,nothing rfl⟩
  case path =>
    rw [flatPattern] at known
    rw [patBinds] at pick
    dsimp only at pick
    split at pick <;> try contradiction
    cases pick
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
    rw [Nat.add_comm 2] at check sites
    exact ⟨b,.nil,nothing (noBinding known check sites unit clear)⟩
  all_goals rw [patBinds.eq_def] at pick; cases pick

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
