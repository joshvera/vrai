import Pipeline.Surface.Tr.FragmentCopy

/-! # Experimental F0019 / #248, local copies through empty scopes -/

namespace Pipeline.Surface.Tr.Fragment.Copy
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)
open Scope (Live VisibleAt Seen)

variable {s : Schema} {h : Header} {hs : List Header} {id d n : Nat} {st last : St}
  {w : Writes} {ns : List String} {ss : List SStmt} {e : SExpr} {p outer : Span}
  {sc : List (String × Check.Ty × Check.Opaque)} {cx : Cx} {Γ : TyEnv}

theorem Init.ranges (tree : Init s h ns e w n) (loc : Syntax.Located p e) : Fits e.sp w := by
  induction tree generalizing p with
  | value t => exact (t.ranges loc).1
  | group _ _ _ ih =>
    obtain ⟨_,_,sub,lt,child⟩ := loc.suffix
    exact Nested.enclose (widen (ih child.nil) (within child.nil)) sub lt

theorem Checked.ranges (more : Checked s h ns ss e w n) (loc : Syntax.Suffix p ss e) :
    Fits p w := by
  induction more generalizing p with
  | done test => exact widen (test.ranges loc.nil) (within loc.nil)
  | step b tree _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_location (b := b) loc
    exact (tree.ranges l).concat (ih r) (within l) sub sep

theorem Checked.bounds (ok : Checked s h [] ss e w n) (shape : h.2.body = .mk ss e outer)
    (placed : Syntax.Placed h.2) : Fits h.2.span w := by
  obtain ⟨_,sub,loc⟩ := placed.suffix shape
  exact widen (ok.ranges loc) sub

/-- A group opens an empty scope, preserves the child's literal flags
and restores the entire body while retaining both recording tables. -/
theorem Init.run (tree : Init s h ns e w n) (loc : Syntax.Located p e) :
    Lookup.Run (Scope.access h ns) s h e w n := by
  induction tree with
  | value t => exact (t.runs loc).1
  | group body sp _ ih =>
    intro st id d want slots depth ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
    obtain ⟨here,rest⟩ := slots.mark
    obtain ⟨lit,negLit,run,_⟩ :=
      ih loc.group (st := inScope [] st) (d := d) ⟨under rest.1 _,rest.2⟩ (by omega) ctx
    rw [write_under] at run
    refine ⟨lit,negLit,fresh_int_step (d := d+4) here (by simp [Expr.k]) ctx ?_⟩
    rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
    simp only [Expr.k]
    have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {t : St} :
        (tryCatch act k).run t = tryCatch (act.run t) (fun diag => (k diag).run t) := rfl
    rw [blockAt]
    simp only [scope,enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run,
      List.forIn_nil,StateT.run_pure]
    unfold inScope at run
    rw [run]
    rfl

theorem Checked.visit (ok : Checked s h ns ss e w n) (loc : Syntax.Suffix p ss e)
    (live : Live h id ns sc st) (ready : Ready s h id st w.types) (fuel : 6 * n ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey h) st w.types w.names)) := by
  induction ok generalizing st sc p with
  | done test =>
    have run := test.run loc.nil (live.slots ready) (d := d) (by omega)
    rw [write_under] at run
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ns ss e u v n j tree _ ih =>
    obtain ⟨l,_,_,_,r⟩ := binding_location (b := b) loc
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    obtain ⟨_,_,run,_⟩ := tree.run l (live.slots fresh.append.1) (d := d) (by omega) (.inl rfl)
    rw [write_under] at run
    obtain ⟨out,rest⟩ := ih r (live.push _ _ _ _) ((fresh.locals u.names).append.2) (by omega)
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact visitAt_cons b run rest

/-- With zero statements the checker returns the tail value directly.
A comparison has no literal flags, so both cases leave the same frame. -/
theorem Checked.block (ok : Checked s h [] ss e w n) (loc : Syntax.Suffix p ss e)
    (fresh : Ready s h id (enterBody id h st) w.types) (fuel : 6 * n ≤ d) :
    (blockAt (d+3+1) (.mk ss e outer) (some .bool)).run (enterBody id h st) =
      .ok ({ty := .bool},write id (headerKey h) (enterBody id h st) w.types w.names) := by
  have live := Scope.start h id st
  cases ss with
  | cons =>
    obtain ⟨_,visited⟩ := ok.visit loc live fresh fuel
    exact Nested.pop visited
  | nil =>
    cases ok with
    | done test =>
      have slots : Scoped s h id (enterBody id h st) w.types w.names :=
        ⟨fresh,fun a _ => (live a.2).2 (by simp)⟩
      apply slots.group
      intro u available
      exact test.run loc.nil ⟨available.1,fun a mem => ⟨by simp,fun _ => available.2 a mem⟩⟩ fuel


theorem Init.translate (tree : Init s h ns e w n)
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (loc : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx w) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ .int, tr fuel .empty Γ cx e = .ok ⟨.int,t⟩ := by
  induction tree generalizing fuel with
  | value t => exact t.translate env plain scalar loc safe (.inl saved) fuel depth
  | group _ _ _ ih =>
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨t,run⟩ := ih loc.group saved.tail j (by omega)
    refine ⟨t,?_⟩
    rw [tr,plain.want]
    change trBlock (j+1) .empty Γ cx [] _ = _
    rw [trBlock.eq_def]
    exact run

theorem Checked.translate (ok : Checked s h ns ss e w n)
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (sub : Syntax.Inside outer p) (loc : Syntax.Suffix p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx w)
    (fuel : Nat) (depth : 3 * n + 1 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | done test =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,run⟩ := test.translate env plain scalar (raiseLoc sub loc.nil) safe saved d (by omega)
    refine ⟨t,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b tree _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,q,inside,_,r⟩ := binding_location (b := b) loc
    obtain ⟨i,run⟩ := tree.translate env plain scalar (raiseLoc sub l) safe saved.seq.1
      d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text) plain scalar (sub.trans inside) r safe
      saved.seq.2 (d+1) (by omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl

theorem Checked.advance (ok : Checked s h [] ss e w n) (shape : h.2.body = .mk ss e outer)
    (kind : h.2.kind = .fn) (lim : n ≤ 272) (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st)
    (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finishParams w.types w.names id h st) ∧
      LoopReady s id hs (finishParams w.types w.names id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨bounds,paths⟩ := ok.bounds shape placed
  obtain ⟨_,_,loc⟩ := placed.suffix shape
  let t := enterBody id h st
  have fresh : Ready s h id t w.types :=
    ⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      bounds.unique,fun a m => ready.fresh (.head _) (bounds.inside a m)⟩
  have checked := ok.block loc fresh (outer := outer) (d := 99996) (by omega)
  refine ⟨?_,written_suffix ready bounds.inside paths.1⟩
  have run : (checkBody id h.2).run t =
      .ok ((),write id (headerKey h) t w.types w.names) := by
    simp only [checkBody,kind,Check.block,shape,StateT.run_bind]
    rw [show checkDepth = 99996 + 3 + 1 from rfl,checked]
    rfl
  rw [bodyLoop_cons ready.scope sig hit,run]
  rfl

theorem Checked.predicate (ok : Checked s h [] ss e w n) (shape : h.2.body = .mk ss e outer)
    (lim : n ≤ 272) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams w.types w.names id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨bounds,paths⟩ := ok.bounds shape placed
  obtain ⟨_,sub,loc⟩ := placed.suffix shape
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  obtain ⟨t,run⟩ := ok.translate (Scope.origin h last)
    (show NamedLt.Plain (NamedLt.bound h last).st by rw [state]; exact plain)
    (show Scalar s id (NamedLt.bound h last).st by rw [state]; exact scalar)
    sub loc (fun _ => written_no_bv bounds ready body plain scalar)
    ⟨(written_types bounds ready body).1,(written_names paths ready body).1⟩ 999
    (by omega)
  have count : h.2.selfParam.toList.length + h.2.params.length = 1 := by
    have params := sig.2.2
    unfold Params at params
    split at params
    · rename_i absent empty
      simp [parameterTypes, absent, empty] at arity
    · rename_i self empty
      rw [self, empty]; rfl
    · rename_i _ _ _ absent one
      rw [absent, one]; rfl
    · contradiction
  have checked : (NamedLt.context h last).checkedState h.2 = .ok (NamedLt.bound h last) := by
    simp only [Cx.checkedState,NamedLt.context,plain.effects]; rfl
  unfold NamedLt.context at checked
  refine ⟨t,?_⟩
  simp only [statePredFn,count,beq_self_eq_true,↓reduceIte,shape,checked,Bind.bind,Except.bind]
  change trBlockAt 1000 .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .bool ss e = _
  rw [trBlockAt,run]
  rfl

end Pipeline.Surface.Tr.Fragment.Copy
