import Pipeline.Surface.Tr.Whole.Records.BodyEndpointPatternWrite

/-! F0019, #440. Separate scalar wrapper writes from lookups that
can enter declaration types. Record literals share these lookups
with standalone paths, even for shorthand without an exprAt. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St V M)
open BodyExpr.Lexical (Keeps)
open BodyHistory.Index (extent)
open RecordVisit (Header Ordered inputs)
open BoundOrigin (constantStart)

variable {b a z r : St} {u d : Nat} {s t : Span} {w : Option Check.Ty}
  {p : _root_.Surface.Path} {ts : List TypeExpr} {v : V} {rows : List RecordVisit.Row}
  {base : Option Expr}

theorem AliasWrite.source (write : AliasWrite u t d b) (env : Environment r b) :
    Source u t r d := by
  obtain ⟨_,_,_,_,_,_,_,pre,_,ok,_,run,hit⟩ := write
  exact hit.source ok run (env.advance pre).declaration

theorem Written.generic {key ty} (hit : Written u t b z) (valid : Valid b)
    (env : Environment r b)
    (run : (Check.instGenericAt d key ts s).run b = .ok (ty,z)) : Source u t r d := by
  obtain ⟨n,le,tys,m,args,last⟩ := NamedDispatch.HeaderName.Children.orderedGeneric run
  have checked := arguments args valid
  rcases hit.cut m with early | late
  · obtain ⟨_,_,_,_,_,pre,ok,field,write,_⟩ := checked.locate early
    exact (write.source ok field (env.advance pre)).more le
  cases last with
  | done => exact (late.changed rfl).elim
  | result make => exact (late.changed (BoundOrigin.resultTables make).2).elim
  | inst call =>
    cases n with
    | zero => rw [Check.instTysAt] at call; contradiction
    | succ j =>
      have safe : Index.Safe (extent b) (ts.mapM (Check.tyAt (j+1))) := by
        have ih := Index.step (j+1)
        checker_index
      obtain ⟨_,ready,good⟩ := safe (Index.Extent.refl _) valid args
      exact .instanceOf le (env.advance checked.progress) ready good
        (late.instanceVisit ready good call).1 call late

theorem Written.recordHeader (hit : Written u t b z) (valid : Valid b) (env : Environment r b)
    (head : Header d ts b z) : Source u t r d := by
  induction head with
  | same eq => exact (hit.changed eq).elim
  | inst run => exact hit.generic valid env run
  | ctor run =>
    obtain ⟨k,le,write⟩ := hit.constructorLookup valid run
    exact (write.source env).more (by omega)
  | @seq b a z _ pre ready _ left right =>
    rcases hit.cut a with early | late
    · exact left early valid env
    exact right late ready (env.advance pre)

private def PathFrame (r : St) (u : Nat) (t : Span) (w : Option Check.Ty) (d : Nat) (a : St) :=
  Source u t r d ∨ (a.tyAt.get? (u,t.lo,t.hi) = none ∧ Valid a ∧
    Environment r a ∧ Index.Good (extent a) w)

local notation "Tracks" => Keeps (PathFrame r u t w d)

private theorem advance {α : Type} [Index.Bound α] {f : M α}
    (eff : Pass.Safe f) (safe : ∀ k, Index.Good k w → Index.Safe k f)
    (source : ∀ {a v z}, Valid a → Environment r a → Written u t a z →
      f.run a = .ok (v,z) → Source u t r d) : Tracks f := by
  intro a prior v z run
  rcases prior with found | ⟨empty,valid,env,good⟩
  · exact .inl found
  by_cases clear : z.tyAt.get? (u,t.lo,t.hi) = none
  · obtain ⟨le,ok,_⟩ := safe _ good (Index.Extent.refl _) valid run
    exact .inr ⟨clear,ok,env.advance (eff.progress run),Index.Bound.more le good⟩
  exact .inl (source valid env ⟨empty,clear⟩ run)

open Lean Elab Tactic in
local elab "path_type_effect" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``PathFrame).getPrefix ++ `PathRules)
    (fun goal => goal.assumption) g
  replaceMainGoal []

private theorem noteFrame (sp res) : Tracks (Check.noteRes sp res) := by
  apply advance (Pass.Safe.noteRes _ _) (fun _ _ => Index.Safe.noteRes _ _)
  intro a v z _ _ hit run
  exact (hit.changed (Safe.noteRes (r := a) sp res rfl run)).elim

private theorem pathFrame {path} : Tracks (Check.pathExprAt (d+1) path w) := by
  have constant : ∀ key sp, Tracks (Check.constTyAt d key sp) := by
    intro key sp
    apply advance ((Pass.step _).constTyAt _ _) (fun _ _ => (Index.step _).constTyAt _ _)
    intro a ty z valid env hit run
    cases d with
    | zero => rw [Check.constTyAt] at run; contradiction
    | succ n =>
      obtain ⟨_,row,y,_,check,write⟩ := hit.constTy run
      have start : Environment r (constantStart a key row) :=
        ⟨⟨env.names,env.types,env.structs⟩,env.constants,env.units⟩
      exact (write.source (Valid.constantStart valid) check start).more (Nat.le_succ _)
  have ctor : ∀ p, Tracks (Check.resolveCtorAt d p w) := by
    intro p
    apply advance ((Pass.step _).resolveCtorAt _ _) (fun _ good => (Index.step _).resolveCtorAt _ _ good)
    intro a v z valid env hit run
    obtain ⟨k,le,write⟩ := hit.constructorLookup valid run
    exact (write.source env).more (by omega)
  have note : ∀ sp res, Tracks (Check.noteRes sp res) := noteFrame
  rw [Check.pathExprAt.eq_def]
  dsimp only
  unfold Check.usedCtor Check.lookup Check.qualify Check.scopedPath Check.variantCtors Check.defOf
  path_type_effect

theorem Written.pathLookup (hit : Written u t b z) (valid : Valid b)
    (env : Environment r b) (good : Index.Good (extent b) w)
    (run : (Check.pathExprAt d p w).run b = .ok (v,z)) : Source u t r d := by
  cases d with
  | zero => rw [Check.pathExprAt] at run; contradiction
  | succ n =>
    have endFrame := pathFrame (r := r) (u := u) (t := t) (w := w)
      (.inr ⟨hit.1,valid,env,good⟩) run
    exact (endFrame.resolve_right (fun empty => hit.2 empty.1)).more (Nat.le_succ _)

private theorem genericFrame {member} :
    Tracks (Check.exprBodyAt (d+1) (.mk (.genericPath p ts member) s) w) := by
  have inst : ∀ key sp, Tracks (Check.instGenericAt d key ts sp) := by
    intro key sp
    apply advance ((Pass.step _).instGenericAt _ _ _) (fun _ _ => (Index.step _).instGenericAt _ _ _)
    intro a ty z valid env hit run
    exact hit.generic valid env run
  have note : ∀ sp res, Tracks (Check.noteRes sp res) := noteFrame
  rw [Check.exprBodyAt.eq_def]
  dsimp only [Expr.k]
  unfold Check.qualify Check.scopedPath Check.variantCtors Check.defOf
  path_type_effect

/-- A standalone path can force a constant type, a constructor alias
or a generic instantiation. Recording its resolution cannot fill tyAt. -/
theorem Written.pathInputs {kind pos} (hit : Written u t b z) (valid : Valid b)
    (env : Environment r b) (good : Index.Good (extent b) w)
    (form : PathVisit.Form kind pos)
    (body : (Check.exprBodyAt (d+1) (.mk kind s) w).run b = .ok (v,z)) : Source u t r d := by
  cases form with
  | plain =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    exact hit.pathLookup valid env good body
  | generic =>
    have last := genericFrame (r := r) (u := u) (t := t) (w := w)
      (.inr ⟨hit.1,valid,env,good⟩) body
    exact last.resolve_right (fun empty => hit.2 empty.1)

inductive ScalarLeaf : ExprKind → Prop where
  | boolean : ScalarLeaf (.bool x)
  | integer : ScalarLeaf (.int n)
  | decimal : ScalarLeaf (.floatLit raw)
  | character : ScalarLeaf (.charLit c)
  | string : ScalarLeaf (.strLit str)
  | bits : ScalarLeaf (.bitVec raw)
  | receiver : ScalarLeaf .selfValue

theorem ScalarLeaf.unchanged {kind} (form : ScalarLeaf kind)
    (body : (Check.exprBodyAt d (.mk kind s) w).run b = .ok (v,z)) : z.tyAt = b.tyAt := by
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    have keep : Keeps (fun st => entries st = entries b)
        (Check.exprBodyAt (d+1) (.mk kind s) w) := by
      rw [Check.exprBodyAt.eq_def]
      cases form <;> dsimp only [Expr.k]
      all_goals try unfold Check.bvWant
      all_goals early_type_effect
    exact keep rfl body

/-- Both an intrinsic probe and a full scalar check first record the
type at the wrapper, even when the expected check narrows a literal. -/
theorem Written.scalar {kind} (hit : Written u t b z) (form : ScalarLeaf kind)
    (run : ValueRun d b (.mk kind s) w z) :
    ∃ raw a m, (Check.exprBodyAt d (.mk kind s) w).run b = .ok (raw,a) ∧
      (Check.exprInnerAt (d+1) (.mk kind s) w).run b = .ok (raw,m) ∧
      RootWrite u t b a m (.mk kind s) raw := by
  obtain ⟨_,_,_,body,inner,_,child | root⟩ := hit.value run
  · exact (child.changed (form.unchanged body)).elim
  exact ⟨_,_,_,body,inner,root⟩

/-- Cut the ordered row trace at the first change. A shorthand can
contribute a declaration endpoint, but it has no exprAt of its own. -/
theorem Written.fieldVisits (hit : Written u t b z) (env : Environment r b)
    (order : Ordered d b rows z) :
    Source u t r d ∨ ∃ ls name x rs a m w v, rows = ls ++ (name,some x) :: rs ∧
      Ordered d b ls a ∧ (Check.exprAt d x w).run a = .ok (v,m) ∧ Valid a ∧
      Index.Good (extent a) w ∧ Written u t a m ∧ Ordered d m rs z := by
  induction order with
  | nil => exact (hit.changed rfl).elim
  | @short b a z name ty v rest run valid dest tail ih =>
    rcases hit.cut a with early | late
    · exact .inl (early.pathLookup valid env dest run)
    have pre := ((Pass.step d).pathExprAt _ _).progress (b := true) run
    rcases ih late (env.advance pre) with source | ⟨ls,id,x,rs,_,_,_,_,rfl,left,more⟩
    · exact .inl source
    exact .inr ⟨_::ls,id,x,rs,_,_,_,_,rfl,.short run valid dest left,more⟩
  | @value b a z x w v rest name run valid dest tail ih =>
    rcases hit.cut a with early | late
    · exact .inr ⟨[],name,x,rest,_,_,_,_,rfl,.nil,run,valid,dest,early,tail⟩
    have pre := ((Pass.step d).exprAt _ _).progress (b := true) run
    rcases ih late (env.advance pre) with source | ⟨ls,id,y,rs,_,_,_,_,rfl,left,more⟩
    · exact .inl source
    exact .inr ⟨_::ls,id,y,rs,_,_,_,_,rfl,.value run valid dest left,more⟩

/-- The only expression writers are the written fields and the
optional spread. All other first writes come from a smaller checked
type visit, including a constructor alias or a shorthand constant. -/
theorem Written.recordInputs (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.struct p ts rows base) s) w).run b = .ok (v,z)) :
    Source u t b d ∨ ∃ x, ((∃ name, (name,some x) ∈ rows) ∨ base = some x) ∧
      ChildWrite u t b z (.mk (.struct p ts rows base) s) x := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.structExprAt] at body; contradiction
  | succ d =>
    obtain ⟨first,last,head,start,keep,order,finish,same⟩ := RecordVisit.schedule body valid good
    rcases hit.cut first with early | late
    · exact .inl ((early.recordHeader valid (.refl _) head).more (Nat.le_succ _))
    have written : Written u t first last := ⟨late.1,fun empty => late.2 (by rwa [same])⟩
    rcases written.fieldVisits ((Environment.refl b).advance start) order with
      source | ⟨ls,name,x,rs,a,m,_,_,eq,pre,run,ok,dest,write,post⟩
    · exact .inl (source.more (Nat.le_succ _))
    obtain ⟨window,_⟩ := RecordVisit.inputWindow (s := s) (p := p) eq start keep
      pre.visits ok post.visits finish
    obtain ⟨_,visit⟩ := ValueRun.full run
    refine .inr ⟨x,?_,_,_,_,_,window.slice,dest,visit,write⟩
    have mem : (name,some x) ∈ inputs rows base := by rw [eq]; simp
    rcases List.mem_append.mp mem with field | update
    · exact .inl ⟨name,field⟩
    obtain ⟨y,inside,id⟩ := List.mem_map.mp update
    cases id
    exact .inr (Option.mem_toList.mp inside)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
