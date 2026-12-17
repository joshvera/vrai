import Pipeline.Surface.Tr.Whole.Records.BodyStmtResolver

/-! F0019, #440. Move a successful name resolution across checker
states. The declaration laws here refer only to checker tables. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open Front (CTy)

variable {a : Cx} {b m u z : St} {d i : Nat} {p : _root_.Surface.Path} {t : CTy}
  {cs : List Check.Ctor} {sp : Span}

/-- A generic owner with variant rows handles the query before the
ordinary declaration lookup. Preserve that precedence on replay. -/
def GenericHit (b : St) (key : String) (t : CTy) : Prop :=
  b.genericTypes.contains key = true ∧ ∃ id, t = .def_ id ∧
    (b.monoOrigin.get? id).map Prod.fst = some key ∧ (variants b t).isSome = true

/-- Facts about a checker prefix at a particular checked type.
Only an alias actually used as that type needs to be replayed. -/
structure Prefix (a : Cx) (d : Nat) (b : St) (p : _root_.Surface.Path) (t : CTy) :
    Prop extends ShortTables a b t where
  names : b.names = a.st.names
  generic : b.genericTypes = a.st.genericTypes
  origin : ∀ id, t = .def_ id → b.monoOrigin.get? id = a.st.monoOrigin.get? id
  globalIndex : ∀ key id i, t = .def_ id → b.ctors.get? key = some [(id,i)] →
    ∃ cs k, variants b t = some cs ∧ cs[i]? = some k
  alias : ∀ j y x key target home i m,
    Check.scopedPath.go b b.cur p.segments = (j,[y,x]) →
    b.units[j]!.pre ++ y.text = key → ¬ GenericHit b key t →
    b.names.get? key = some (.alias target home) →
    (Check.resolveCtorAt d p (some t)).run b = .ok (some (t,i),m) →
    (Check.typeNamedAt (d-1) key y).run b = .ok (t,m) →
    Lexical b m ∧ variants m t = variants a.st t ∧
      ∃ z, (Check.typeNamedAt (checkDepth-1) key y).run (replay a) = .ok (t,z) ∧
        variants z t = variants a.st t

theorem scopeEq (units : b.units = m.units) (u : Nat) (xs : List Ident) :
    Check.scopedPath.go b u xs = Check.scopedPath.go m u xs := by
  induction u, xs using Check.scopedPath.go.induct b with
  | case1 u h a tail c hit ih =>
    rw [Check.scopedPath.go.eq_def b, Check.scopedPath.go.eq_def m, ← units]
    simp only [hit, ih]
  | case2 u h a tail miss =>
    rw [Check.scopedPath.go.eq_def b, Check.scopedPath.go.eq_def m, ← units]
    simp only [miss]
  | case3 u r h =>
    rw [Check.scopedPath.go.eq_def b, Check.scopedPath.go.eq_def m]
    split <;> first | rfl | exact False.elim (h _ _ _ rfl)

/-- A successful resolution preserves lexical scope and yields the
same valid tag in the final declaration. -/
def Kept (a : Cx) (b m : St) (t : CTy) (i : Nat)
    (query : M (Option (CTy × Nat))) : Prop :=
  Lexical b m ∧ variants m t = variants a.st t ∧
  (∃ cs k, variants m t = some cs ∧ cs[i]? = some k) ∧
  ∃ z, query.run (replay a) = .ok (some (t,i),z)

theorem foundIndex {name : String}
    (index : cs.findIdx? (·.name == name) = some i) : ∃ k, cs[i]? = some k := by
  rw [List.findIdx?_eq_fst_find?_zipIdx] at index
  obtain ⟨⟨f,j⟩,found,rfl⟩ := Option.map_eq_some_iff.mp index
  exact ⟨f,List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)⟩

private def declared (n : Nat) (key : String) (y x : Ident) : M (Option (CTy × Nat)) := do
  let vt? : Option CTy ← match (← get).names.get? key with
    | some (.def_ id) => pure (some (.def_ id))
    | some (.alias ..) => pure (some (← Check.typeNamedAt n key y))
    | none => pure none
  let some vt := vt? | return none
  let some cs ← Check.variantCtors vt | return none
  match cs.findIdx? (·.name == x.text) with
  | some i => return some (vt,i)
  | none => Check.err x.span s!"{y.text} has no constructor {x.text}"

private theorem declaredHit (same : Prefix a (d+1) b p t) {key : String} {y x : Ident} {j : Nat}
    (actual : (Check.resolveCtorAt (d+1) p (some t)).run b = .ok (some (t,i),m))
    (pathScope : Check.scopedPath.go b b.cur p.segments = (j,[y,x]))
    (keyAt : b.units[j]!.pre ++ y.text = key) (ordinary : ¬ GenericHit b key t)
    (hit : (declared d key y x).run b = .ok (some (t,i),m)) :
    Kept a b m t i (declared (checkDepth-1) key y x) := by
  unfold Kept
  unfold declared at hit ⊢
  simp only [StateT.run_bind,StateT.run_get,pure_bind,← same.names] at hit ⊢
  split at hit
  · rename_i id keyEq
    simp only [StateT.run_bind,variantRun,BodyHistory.okBind] at hit
    split at hit
    · rename_i cs rows
      split at hit
      · rename_i k index
        cases hit
        obtain ⟨c,slot⟩ := foundIndex index
        refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,same.tags,⟨cs,c,rows,slot⟩,replay a,?_⟩
        simp only [StateT.run_bind,variantRun,BodyHistory.okBind,replayVariants,← same.tags,rows,index]
        rfl
      · contradiction
    · cases hit
  · rename_i target home keyEq
    obtain ⟨u,z,aliasRun,after⟩ := bindRun hit
    simp only [StateT.run_bind,variantRun,BodyHistory.okBind] at after
    split at after
    · rename_i cs rows
      split at after
      · rename_i k index
        cases after
        obtain ⟨lex,tags,v,recheck,view⟩ := same.alias _ _ _ _ _ _ _ _ pathScope keyAt
          ordinary keyEq actual aliasRun
        obtain ⟨c,slot⟩ := foundIndex index
        refine ⟨lex,tags,⟨cs,c,rows,slot⟩,v,?_⟩
        simp only [StateT.run_bind,recheck,variantRun,BodyHistory.okBind,view,← tags,rows,index]
        rfl
      · contradiction
    · cases after
  · cases hit

theorem Prefix.resolve (same : Prefix a (d+1) b p t)
    (hit : (Check.resolveCtorAt (d+1) p (some t)).run b = .ok (some (t,i),m)) :
    Kept a b m t i (Check.resolveCtor p (some t)) := by
  have scope : (Check.scopedPath p).run b = .ok (Check.scopedPath.go b b.cur p.segments,b) := rfl
  have final : (Check.scopedPath p).run (replay a) = .ok (Check.scopedPath.go b b.cur p.segments,replay a) := by
    rw [scopeEq (m := replay a) same.units, same.unit]; rfl
  unfold Kept
  have actual := hit
  rw [Check.resolveCtorAt.eq_def] at hit
  rw [Check.resolveCtor,show checkDepth = (checkDepth-1)+1 from rfl,Check.resolveCtorAt.eq_def]
  simp only [StateT.run_bind,scope,final,BodyHistory.okBind,StateT.run_get,pure_bind] at hit ⊢
  generalize pathScope : Check.scopedPath.go b b.cur p.segments = pair at hit ⊢
  obtain ⟨j,xs⟩ := pair
  match xs with
  | [] | _::_::_::_ => dsimp only at hit; cases hit
  | [x] =>
    simp only [StateT.run_bind,variantRun,BodyHistory.okBind,replayVariants,← same.tags,← same.units] at hit ⊢
    cases rows : variants b t <;> rw [rows] at hit <;> dsimp only at hit ⊢
    case' some cs =>
      cases index : cs.findIdx? (·.name == x.text) <;> rw [index] at hit
      case' none => dsimp only at hit ⊢
      case some =>
        cases hit
        obtain ⟨k,slot⟩ := foundIndex index
        exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rows,⟨cs,k,rows,slot⟩,_,rfl⟩
    all_goals
      split at hit <;> rename_i h
      · obtain ⟨_,_,bad,_⟩ := bindRun hit
        contradiction
      simp only [h,Bool.false_eq_true,↓reduceIte,StateT.run_bind,StateT.run_get,pure_bind,← same.globals] at hit ⊢
      split at hit
      · rename_i id tag key
        cases hit
        exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rows,same.globalIndex _ _ _ rfl key,_,rfl⟩
      · contradiction
      · split at hit <;> cases hit
  | [y,x] =>
    simp only [StateT.run_bind,StateT.run_get,pure_bind,← same.units,← same.generic] at hit ⊢
    generalize keyAt : b.units[j]!.pre ++ y.text = key at hit ⊢
    have fallback := declaredHit same actual pathScope keyAt
    split <;> rename_i gen
    · rw [ite_eq_left gen] at hit
      split at hit
      · rename_i id eq
        cases eq
        simp only [StateT.run_bind,StateT.run_get,pure_bind,← same.origin id rfl] at hit ⊢
        split <;> rename_i owner
        · rw [ite_eq_left owner] at hit
          simp only [StateT.run_bind,variantRun,BodyHistory.okBind,(replayVariants a (.def_ id)).trans same.tags.symm] at hit ⊢
          cases rows : variants b (.def_ id) <;> rw [rows] at hit
          · refine fallback ?_ hit
            rintro ⟨_,j,eq,_,present⟩
            rw [rows] at present; contradiction
          · rename_i cs
            dsimp only at hit ⊢
            split at hit
            · rename_i k index
              cases hit
              obtain ⟨c,slot⟩ := foundIndex index
              exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,same.tags,⟨cs,c,rows,slot⟩,_,rfl⟩
            · obtain ⟨_,_,bad,_⟩ := bindRun hit
              contradiction
        · rw [ite_eq_right owner] at hit
          refine fallback ?_ hit
          rintro ⟨_,j,eq,origin,_⟩
          cases eq
          exact owner (beq_iff_eq.mpr origin)
      · refine fallback ?_ hit
        rename_i miss
        rintro ⟨_,j,rfl,_,_⟩
        exact miss _ rfl
    · rw [ite_eq_right gen] at hit
      exact fallback (fun h => gen h.1) hit

/-- Both the scanner's fields and the eventual payload come from
the checked declaration at this index. -/
theorem Prefix.table (same : Prefix a d b p t)
    (unit : a.unit < a.st.units.size) (clear : a.st.opaqueTys = [])
    {opt : Option (List Check.Ctor)}
    (hit : (Check.resolveCtorAt d p (some t)).run b = .ok (some (t,i),m))
    (getRows : (Check.variantCtors t).run m = .ok (opt,u)) :
    Lexical b u ∧ Table a t p i (opt.getD [])[i]!.fields := by
  cases d with
  | zero => rw [Check.resolveCtorAt.eq_def] at hit; contradiction
  | succ d =>
    obtain ⟨lex,tags,⟨cs,k,decl,slot⟩,_,final⟩ := same.resolve hit
    rw [variantRun,decl] at getRows
    cases getRows
    have present := List.getElem?_eq_some_iff.mp slot
    rw [show (some cs).getD [] = cs from rfl,getElem!_pos cs i present.choose,present.choose_spec]
    exact ⟨lex,tableOfResolution clear unit (tags.symm.trans decl) final slot⟩

theorem Prefix.path (same : Prefix a (d+1) b p t)
    (unit : a.unit < a.st.units.size) (clear : a.st.opaqueTys = []) :
    Lookups a (d+2) b (.mk (.path p) sp) t := by
  rw [Lookups]
  refine ⟨?_,?_⟩
  · intro m short miss
    obtain ⟨rfl,final⟩ := same.toShortTables.transfer short miss
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,bareMiss unit final⟩
  · intro i m cs u hit query
    cases rows : variants b t with
    | none =>
      rw [bare,StateT.run_bind,variantRun,rows,BodyHistory.okBind] at hit
      cases hit
    | some => exact same.table unit clear (bareHit rows hit) query

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard
