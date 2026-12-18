import Pipeline.Surface.Tr.Whole.Records.BodyRecordShorthand

/-! F0019, #440. Select the payload with the recorded owner and
index, even when inference used the global table. The type slot
retains the intrinsic type for values without an integer literal. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyStmt.TypeWrite
open BodyLimits (ScanCx typed)

variable {b a z : St} {v y : V} {e : Expr} {d : Nat} {w : Option Check.Ty} {c : ScanCx}

set_option maxHeartbeats 1000000 in
private theorem noNarrow (stored : Stored a e.sp v.ty) (plain : v.lit = none)
    (run : (Check.expectedV e v w).run a = .ok (y,z)) : Stored z e.sp v.ty := by
  cases w with
  | none => cases run; exact stored
  | some t =>
    have ok := (BodyExpr.expectedResult run).1 t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,
      ↓reduceIte,Check.expectTy,pure_bind,plain,Option.map_none,Option.getD_none,Bool.and_false] at run
    repeat' first | split at run | solve | cases run; exact stored
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      repeat' first | split at final | cases final
      all_goals exact stored

theorem ValueRun.typedBody (run : ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,a)) (plain : v.lit = none)
    (saved : Saved c z e.sp) : typed c e.sp = some v.ty := by
  apply saved.stable.2.trans
  obtain ⟨_,full | raw⟩ := run
  · rw [Check.exprAt] at full
    obtain ⟨_,_,inner,last⟩ := bindRun full
    obtain ⟨_,hit⟩ := BodyExpr.innerRun inner
    rw [body] at hit
    cases hit
    exact noNarrow (BodyStmt.TypeWrite.inner body inner) plain last _ saved.active saved.stable.1
  obtain ⟨_,hit⟩ := BodyExpr.innerRun raw
  rw [body] at hit
  cases hit
  exact BodyStmt.TypeWrite.inner body raw _ saved.active saved.stable.1

namespace RecordVisit
open BodyStmt.Guard (variants variantRun foundIndex Registry)

/-- The checker can select a tag from the type itself, or from the
unit's global table when the literal has no matching expectation. -/
inductive Tag (st : St) : Check.Ty → Nat → Prop where
  | localIndex (decl : variants st t = some cs) (slot : cs[i]? = some k) : Tag st t i
  | globalIndex {id : Nat} (row : st.ctors.get? key = some [(id,i)]) : Tag st (.def_ id) i

variable {p : _root_.Surface.Path} {t : Check.Ty} {i : Nat} {cs : List Check.Ctor}

private theorem indexOf {name : String} (decl : variants b t = some cs)
    (index : cs.findIdx? (·.name == name) = some i) : Tag b t i :=
  let ⟨_,hit⟩ := foundIndex index
  .localIndex decl hit

theorem tag (hit : (Check.resolveCtorAt (d+1) p w).run b = .ok (some (t,i),a)) :
    Tag a t i := by
  have scope : (Check.scopedPath p).run b = .ok (Check.scopedPath.go b b.cur p.segments,b) := rfl
  rw [Check.resolveCtorAt.eq_def] at hit
  simp only [StateT.run_bind,scope,okBind,StateT.run_get,pure_bind] at hit
  generalize Check.scopedPath.go b b.cur p.segments = pair at hit
  obtain ⟨j,xs⟩ := pair
  match xs with
  | [] | _::_::_::_ => dsimp only at hit; cases hit
  | [x] =>
    cases w <;> simp only [StateT.run_bind,variantRun,okBind] at hit
    case' some u =>
      cases rows : variants b u <;> rw [rows] at hit <;> dsimp only at hit
      case' some cs =>
        split at hit
        case' h_1 =>
          rename_i _ index
          cases hit
          exact indexOf rows index
    all_goals
      split at hit
      · obtain ⟨_,_,bad,_⟩ := bindRun hit; contradiction
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at hit
      split at hit
      · rename_i _ _ key
        cases hit
        exact .globalIndex key
      · contradiction
      · split at hit <;> cases hit
  | [y,x] =>
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at hit
    split at hit
    case' isTrue =>
      split at hit
      case' h_1 =>
        simp only [StateT.run_bind,StateT.run_get,pure_bind] at hit
        split at hit
        case' isTrue =>
          simp only [StateT.run_bind,variantRun,okBind] at hit
          split at hit
          case' h_1 =>
            rename_i cs rows
            split at hit
            · rename_i _ index
              cases hit
              exact indexOf rows index
            · obtain ⟨_,_,bad,_⟩ := bindRun hit; contradiction
    all_goals
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at hit
      split at hit
      · simp only [StateT.run_bind,variantRun,okBind] at hit
        split at hit
        · rename_i _ rows
          split at hit
          · rename_i _ index
            cases hit
            exact indexOf rows index
          · contradiction
        · cases hit
      · obtain ⟨_,_,_,last⟩ := bindRun hit
        simp only [StateT.run_bind,variantRun,okBind] at last
        split at last
        · rename_i _ rows
          split at last
          · rename_i _ index
            cases last
            exact indexOf rows index
          · contradiction
        · cases last
      · cases hit

/-- Allocated rows survive lazy instantiation, including a type
allocated while resolving an alias in a qualified name. -/
private theorem variantsLater (later : Pass.Tables a z)
    (good : Index.Good (Index.extent a) t) : variants a t = variants z t := by
  cases t <;> try rfl
  case def_ id =>
    simp only [variants,getElem!_def,later.rows id (Index.Good.allocated good)]

theorem Tag.payload (found : Tag a t i) (valid : Index.Good (Index.extent a) t)
    (later : Pass.Tables a c.st) (registry : Registry c.st) :
    c.literalCtor t (some (.ctor t i)) =
      some (i,((variants a t).getD [])[i]!.fields) := by
  have same := variantsLater later valid
  have slot : ∃ ks k, variants a t = some ks ∧ ks[i]? = some k := by
    cases found with
    | localIndex decl pos => exact ⟨_,_,decl,pos⟩
    | globalIndex hit =>
      rw [same]
      exact registry _ _ _ (by rwa [later.globals])
  obtain ⟨ks,k,decl,pos⟩ := slot
  simp only [Cx.literalCtor,BodyStmt.Guard.ctorInfo,← same,decl,BodyStmt.Guard.rows,
    List.getElem?_map,pos,beq_self_eq_true,getElem!_def,Option.getD_some]
  rfl

theorem payload {opt} (hit : (Check.resolveCtorAt d p w).run b = .ok (some (t,i),a))
    (check : (Check.variantCtors t).run a = .ok (opt,z))
    (valid : Index.State (Index.extent b) b) (expect : Index.Good (Index.extent b) w)
    (later : Pass.Tables z c.st) (registry : Registry c.st) :
    c.literalCtor t (some (.ctor t i)) = some (i,(opt.getD [])[i]!.fields) := by
  rw [variantRun] at check
  cases check
  cases d with
  | zero => rw [Check.resolveCtorAt] at hit; contradiction
  | succ d =>
    have good := ((Index.step (d+1)).resolveCtorAt _ _ expect (Index.Extent.refl _) valid hit).2.2
    exact (tag hit).payload (by checker_index) later registry

end RecordVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
