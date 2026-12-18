import Pipeline.Surface.Tr.Whole.Records.BodyEndpointOperand
import Pipeline.Surface.Tr.Whole.Records.BodyNameIf

/-! F0019, #440. A conditional can change its inference order with
the expected type. Identify the input by its source position and
lift the selected name separately for every successful visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory NamedDispatch Conditions
open BodyLimits (ScanCx RequestRoots roots)

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {e x y : Expr} {q : _root_.Surface.Block} {s sp : Span} {kind : ExprKind}
  {P R : Expr → Prop} {n i j : Nat} {err : BodyLimits.Problem}

/-- The statement itself fixes the initializer, even when later
checker visits choose a different expectation. -/
theorem NamedDispatch.BlockInputs.uniform (seen : BlockInputs P q)
    (lift : ∀ x, (∀ {Q}, BlockInputs Q q → Q x) → R x) : BlockInputs R q := by
  obtain ⟨ss,tail,pos⟩ := q
  obtain ⟨_,lets⟩ := seen
  refine ⟨lift tail (fun hit => hit.1),?_⟩
  intro stmt mem
  obtain ⟨_,_,rhs,_,eq,known,_⟩ := lets stmt mem
  refine ⟨_,_,rhs,_,eq,known,lift rhs ?_⟩
  intro Q hit
  obtain ⟨_,_,_,_,same,_,child⟩ := hit.2 stmt mem
  cases eq.symm.trans same
  exact child

theorem Conditions.Covered.uniform (seen : Covered P (BlockInputs P) e)
    (lift : ∀ x, (∀ {Q}, Covered Q (BlockInputs Q) e → Q x) → R x) :
    Covered R (BlockInputs R) e := by
  induction seen with
  | last final =>
    apply Covered.last final
    apply lift
    intro Q hit
    cases hit with
    | last _ ok => exact ok
    | more => exact (final _ _ _ rfl).elim
  | more test yes no ih =>
    refine .more (lift _ ?_) (yes.uniform ?_) (ih ?_)
    · intro Q hit
      cases hit with
      | last final => exact (final _ _ _ rfl).elim
      | more first => exact first
    · intro x select
      apply lift
      intro Q hit
      cases hit with
      | last final => exact (final _ _ _ rfl).elim
      | more _ block => exact select block
    · intro x select
      apply lift
      intro Q hit
      cases hit with
      | last final => exact (final _ _ _ rfl).elim
      | more _ _ tail => exact select tail

/-- One successful visit fixes the source structure. The selected
child must still be available at every other successful visit. -/
def NameInput (e : Expr) : Prop :=
  ∃ d b v w z, Index.State (Index.extent b) b ∧ Index.Good (Index.extent b) w ∧
    (Check.exprBodyAt (d+1) e w).run b = .ok (v,z)

theorem NameInput.ofRun {d b w z} (run : ValueRun d b e w z)
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w) :
    NameInput e := by
  obtain ⟨_,_,body,_⟩ := run.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ => exact ⟨_,_,_,_,_,valid,good,body⟩

theorem NameInput.child (seen : NameInput e) (visit : ChildVisit e x) : NameInput x := by
  obtain ⟨_,_,_,_,_,valid,good,body⟩ := seen
  obtain ⟨_,_,_,_,piece,dest,run⟩ := visit valid good body
  exact ofRun run piece.types.valid dest

theorem NameInput.block (seen : NameInput (.mk (.block q) s)) :
    BlockInputs (ChildVisit (.mk (.block q) s)) q := by
  have inputs {d b v w z} (valid : Index.State (Index.extent b) b)
      (good : Index.Good (Index.extent b) w)
      (body : (Check.exprBodyAt (d+1) (.mk (.block q) s) w).run b = .ok (v,z)) :
      BlockInputs (NamePiece b z (.mk (.block q) s)) q := by
    rw [Check.exprBodyAt.eq_def] at body
    simp only [Expr.k] at body
    exact (PartSlice.block (s := s) valid).inputs body good (fun h => h)
  obtain ⟨_,_,_,_,_,valid,good,body⟩ := seen
  apply (inputs valid good body).uniform
  intro y select d b v w z state want check
  exact select (inputs state want check)

theorem NameInput.conditional (seen : NameInput (.mk (.if_ x q (some y)) s)) :
    let input := ChildVisit (.mk (.if_ x q (some y)) s)
    Covered input (BlockInputs input) (.mk (.if_ x q (some y)) s) := by
  obtain ⟨_,_,_,_,_,valid,good,body⟩ := seen
  have one := conditionalInputs (P := NamePiece _ _ _) body valid good (fun h => h)
  apply one.uniform
  intro child select d b v w z state want check
  exact select (conditionalInputs check state want (fun h => h))

theorem NameInput.branchPath {fuel target} (seen : NameInput (.mk kind s))
    (form : Conditions.Form kind)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j (.job c fuel (.value target)))
    (gap : Frontier err j (.job c fuel (.value target))) :
    ∃ k f y, k < i ∧ ChildVisit (.mk kind s) y ∧
      ChildPath k (.job c f (.value y)) j (.job c fuel (.value target)) := by
  let input := ChildVisit (.mk kind s)
  have hit : ∃ k, k < i ∧ Endpoint input (BlockInputs input) c j
      (.job c fuel (.value target)) k := by
    unfold input
    apply form.follow _ _ path gap
    · rintro t rfl; exact seen.block
    · rintro a t y rfl; exact seen.conditional
  obtain ⟨_,lt,step⟩ := hit
  cases step with
  | value child rest => exact ⟨_,_,_,lt,child,rest⟩
  | block inputs rest =>
    cases rest with
    | down edge tail =>
      obtain ⟨_,_,_,less,child,more⟩ := BlockInputs.step inputs edge tail gap
      exact ⟨_,_,_,Nat.lt_trans less lt,child,more⟩

variable {p : _root_.Surface.Path} {args : List Arg} {fuel : Nat}

/-- Each family supplies one strictly smaller visit, with the same
terminal job. A named call is a value leaf, so a failure at the
parent is excluded by the strict depth inequality. -/
def NameStep (forms : ExprKind → Prop) : Prop :=
  ∀ {kind s i n c j fuel target err}, NameInput (.mk kind s) → forms kind →
    ChildPath i (.job c n (.value (.mk kind s))) j (.job c fuel (.value target)) →
    j < i → Frontier err j (.job c fuel (.value target)) →
    ∃ k f y, k < i ∧ ChildVisit (.mk kind s) y ∧
      ChildPath k (.job c f (.value y)) j (.job c fuel (.value target))

theorem NameStep.branches : NameStep Conditions.Form :=
  fun seen form path _ gap => seen.branchPath form path gap

theorem ChildPath.namesThrough {forms} (step : NameStep forms) (seen : NameInput e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j
      (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    Unwritten c e p.span ∨
      ∃ k f x, k ≤ i ∧ j < k ∧ ¬ NameOperand x.k ∧ ¬ forms x.k ∧
        NameInput x ∧ (x = e ∨ ChildVisit e x) ∧
        ChildPath k (.job c f (.value x)) j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))) := by
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    rcases path.operandVisits hc selected gap with done | ⟨k,f,⟨kind,loc⟩,le,lt,other,via,rest⟩
    · exact .inl done
    have input : NameInput (.mk kind loc) :=
      via.elim (fun eq => eq.symm ▸ seen) seen.child
    by_cases form : forms kind
    · obtain ⟨_,_,sub,less,child,tail⟩ := step input form rest lt gap
      have strict := Nat.lt_of_lt_of_le less le
      have visit : ChildVisit e sub := by
        rcases via with rfl | pre
        · exact child
        exact pre.trans child
      rcases ih _ strict (input.child child) tail with done | ⟨k',f',x,upper,lower,op,stop,hit,inner,more⟩
      · exact .inl (done.child visit)
      refine .inr ⟨k',f',x,Nat.le_trans upper (Nat.le_of_lt strict),lower,op,stop,hit,.inr ?_,more⟩
      rcases inner with rfl | next
      · exact visit
      exact visit.trans next
    exact .inr ⟨k,f,.mk kind loc,le,lt,other,form,input,via,rest⟩

/-- Follow mixed operand and branch paths from the recorded writer.
At a further construct, retain its checked input and the map from
any unwritten name there to the writer's exact interval. -/
theorem ChildPath.boundNamesThrough {forms u key adj} (step : NameStep forms)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel
      (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    ∃ d b z v, EndpointRun (endpoint c key u) key e d b z v ∧
      (Vacant e p.span b z ∧ BodyLimits.resolved (endpoint c key u) p.span ≠ none ∨
        ∃ k f x, k ≤ i ∧ j < k ∧ ¬ NameOperand x.k ∧ ¬ forms x.k ∧ NameInput x ∧
          (∀ {pos}, Unwritten (endpoint c key u) x pos → Vacant e pos b z) ∧
          ChildPath k (.job (endpoint c key u) f (.value x)) j
            (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) := by
  obtain ⟨_,_,_,_,writer⟩ := path.endpointRun hc stored gap
  obtain ⟨_,run⟩ := ValueRun.full writer.checked
  have seen := NameInput.ofRun run writer.valid (Index.Good.some (Index.Nominal.scalar trivial))
  refine ⟨_,_,_,_,writer,?_⟩
  rcases path.namesThrough (c := endpoint c key u) step seen hc selected gap with
    site | ⟨k,f,x,le,lt,op,stop,hit,via,tail⟩
  · exact .inl ⟨site.writer writer selected,gap.namedRead⟩
  refine .inr ⟨k,f,x,le,lt,op,stop,hit,?_,tail⟩
  intro pos site
  rcases via with rfl | child
  · exact Unwritten.writer site writer selected
  exact Unwritten.writer (Unwritten.child site child) writer selected

theorem ChildPath.branchNames (seen : NameInput e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j
      (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    Unwritten c e p.span ∨
      ∃ k f x, k ≤ i ∧ j < k ∧ ¬ NameOperand x.k ∧ ¬ Conditions.Form x.k ∧
        NameInput x ∧ (x = e ∨ ChildVisit e x) ∧
        ChildPath k (.job c f (.value x)) j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))) :=
  path.namesThrough NameStep.branches seen hc selected gap

theorem ChildPath.boundBranchNames {u key adj}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel
      (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    ∃ d b z v, EndpointRun (endpoint c key u) key e d b z v ∧
      (Vacant e p.span b z ∧ BodyLimits.resolved (endpoint c key u) p.span ≠ none ∨
        ∃ k f x, k ≤ i ∧ j < k ∧ ¬ NameOperand x.k ∧ ¬ Conditions.Form x.k ∧ NameInput x ∧
          (∀ {pos}, Unwritten (endpoint c key u) x pos → Vacant e pos b z) ∧
          ChildPath k (.job (endpoint c key u) f (.value x)) j
            (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) :=
  path.boundNamesThrough NameStep.branches hc selected stored gap

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
