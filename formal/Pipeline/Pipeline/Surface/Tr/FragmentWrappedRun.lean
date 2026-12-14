import Pipeline.Surface.Tr.FragmentWrappedPair

/-! # Experimental F0019 / #248, recording and translating grouped comparison operands -/

namespace Pipeline.Surface.Tr.Fragment.Wrapped
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)
open Scope (Live VisibleAt Seen)

variable {s : Schema} {h : Header} {hs : List Header} {id d n : Nat} {st last : St}
  {w : Writes} {ns : List String} {ss : List SStmt} {e : SExpr} {p outer : Span}
  {sc : List (String × Check.Ty × Check.Opaque)} {cx : Cx} {Γ : TyEnv}

open Scope (access Available)
open Capture (at_int)
variable {flat : Writes} {depth : Nat}

theorem fits_order {l r op sp u v}
    (loc : Syntax.Located outer (.mk (.binary op l r) sp))
    (left : Fits l.sp u) (right : Fits r.sp v) (k : TypeMark) :
    Fits sp ((order depth l r u v).mark sp k) ∧ Fits sp ((u.thenWrite v).mark sp k) := by
  cases l; cases r
  obtain ⟨types,names⟩ := (pair_fit loc left right k).2
  refine ⟨?_,types,names⟩
  unfold order
  split
  · obtain ⟨root,tail⟩ := List.pairwise_cons.mp types.unique
    obtain ⟨dr,dl,ne⟩ := List.pairwise_append.mp tail
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    refine ⟨⟨?_,List.pairwise_cons.mpr ⟨?_,List.pairwise_append.mpr
      ⟨dl,dr,fun x i y j => Ne.symm (ne y j x i)⟩⟩⟩,
      (local_join a.span b.span sep left.2 right.2).2⟩
    · simpa only [Writes.mark,Writes.thenWrite,List.forall_mem_cons,List.forall_mem_append,and_comm]
        using types.inside
    · simpa only [Writes.thenWrite,List.forall_mem_append,and_comm] using root
  · exact ⟨types,names⟩

theorem Trace.ranges (tree : Trace s h ns depth e w flat n) :
    ∀ {outer}, Syntax.Located outer e → Fits e.sp w ∧ Fits e.sp flat := by
  induction tree with
  | base old => exact fun loc => old.ranges loc
  | group _ _ _ ih =>
    intro outer loc
    obtain ⟨_,_,sub,lt,child⟩ := loc.suffix
    exact ⟨Nested.enclose (widen (ih child.nil).1 (within child.nil)) sub lt,
      ⟨by simp,by simp [Distinct]⟩,by simp [LocalRange]⟩
  | @pair depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    intro outer loc
    obtain ⟨a,b⟩ := operands loc
    have both := fits_order (depth := depth) loc (il a).1 (ir b).1 .number
    refine ⟨both.1,?_⟩
    unfold start
    split <;> first | exact LocalTail.drop both.2 | exact LocalTail.drop both.1
  | more _ _ _ _ _ il ir =>
    intro outer loc
    obtain ⟨a,b⟩ := operands loc
    have both := pair_fit loc (il a).2 (ir b).1 .number
    exact ⟨both.2,LocalTail.drop both.2⟩

theorem Test.ranges (test : Test s h ns e w n) (loc : Syntax.Located outer e) : Fits e.sp w := by
  cases test with
  | compare _ _ left right =>
    obtain ⟨a,b⟩ := operands loc
    exact (fits_order (depth := 15) loc (left.ranges a).1 (right.ranges b).1 .flag).1

theorem Checked.ranges (more : Checked s h ns ss e w n) (loc : Syntax.Suffix p ss e) :
    Fits p w := by
  induction more generalizing p with
  | old prior => exact prior.ranges loc
  | done test => exact widen (test.ranges loc.nil) (within loc.nil)
  | step b tree _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_location (b := b) loc
    exact (tree.ranges l).concat (ih r) (within l) sub sep

theorem Checked.bounds (ok : Checked s h [] ss e w n) (shape : h.2.body = .mk ss e outer)
    (placed : Syntax.Placed h.2) : Fits h.2.span w := by
  obtain ⟨_,sub,loc⟩ := placed.suffix shape
  exact widen (ok.ranges loc) sub

/-- Entering the empty scope preserves the child's literal flags. The
outer span gets its own type write after the child completes. -/
theorem group_runs (body sp : Span)
    (child : Lookup.Run (access h ns) s h e w n) :
    Lookup.Run (access h ns) s h (.mk (.block (.mk [] e body)) sp) (w.mark sp .number) (n+1) := by
  intro st id d want slots depth ctx
  obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
  obtain ⟨here,rest⟩ := slots.mark
  obtain ⟨lit,negLit,run,_⟩ :=
    child (st := inScope [] st) (d := d) ⟨under rest.1 _,rest.2⟩ (by omega) ctx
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

theorem Trace.runs (tree : Trace s h ns depth e w flat n) (lim : depth ≤ 16) (loc : Syntax.Located p e) :
    Lookup.Run (access h ns) s h e w n ∧ Lookup.Flat (access h ns) s h e flat n := by
  induction tree with
  | base old => exact old.runs loc
  | group body sp _ ih =>
    exact ⟨group_runs body sp (ih (by omega) loc.group).1,fun _ bad => by contradiction⟩
  | pair sp arith single left right il ir =>
    obtain ⟨l,r⟩ := operands loc
    exact ⟨arithmetic sp arith single (left.probe (by omega)) (right.probe (by omega)) (il (by omega) l).1 (ir (by omega) r).1,
      first_flat sp arith single (left.probe (by omega)) (right.probe (by omega)) (il (by omega) l).1 (ir (by omega) r).1⟩
  | more sp arith same _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have flat : Lookup.Flat (access h _) s h _ _ _ := Lookup.more_flat sp arith same (il (by omega) l).2 (ir (by omega) r).1
    exact ⟨Lookup.longer sp arith same flat,flat⟩

/-- The whole operand, even when it contains several nested blocks,
returns the complete incoming body. Both entries in Lookup.Run have the
same writes, which affect neither the body nor its lookups. -/
theorem restore {req : Lookup.Requirement} (run : Lookup.Run req s h e w n)
    (slots : Lookup.Slots req s h id st w)
    (fuel : 6 * n ≤ d) {want : Option Check.Ty} (ctx : want = none ∨ want = some .int) :
    let after := write id (headerKey h) st w.types w.names
    ∃ lit negLit,
      (exprAt (d+3) e want).run st = .ok ({ty := .int,lit,negLit},after) ∧
      (exprInnerAt (d+2) e want).run st = .ok ({ty := .int,lit,negLit},after) ∧
      after.body = st.body ∧ ∀ x, (Check.lookup x).run after =
        .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  intro after
  obtain ⟨lit,negLit,outer,inner⟩ := run slots fuel ctx
  have same : after.body = st.body :=
    (frame _ _ _ _).2.2.2.2.trans (local_frame _ _ _).2.2.1
  refine ⟨lit,negLit,outer,inner,same,fun x => ?_⟩
  simp only [Check.lookup,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,same]
  rfl

theorem Trace.lookups (tree : Trace s h ns depth e w flat n) (lim : depth ≤ 16)
    (loc : Syntax.Located p e) (slots : Lookup.Slots (access h ns) s h id st w)
    (fuel : 6 * n ≤ d) {want : Option Check.Ty} (ctx : want = none ∨ want = some .int) :
    let after := write id (headerKey h) st w.types w.names
    ∃ lit negLit,
      (exprAt (d+3) e want).run st = .ok ({ty := .int,lit,negLit},after) ∧
      (exprInnerAt (d+2) e want).run st = .ok ({ty := .int,lit,negLit},after) ∧
      after.body = st.body ∧ ∀ x, (Check.lookup x).run after =
        .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  exact restore (tree.runs lim loc).1 slots fuel ctx

theorem Test.run (test : Test s h ns e w n) (loc : Syntax.Located p e)
    (slots : Lookup.Slots (access h ns) s h id st w) (fuel : 6 * n ≤ d) :
    (exprAt (d+3) e (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st w.types w.names) := by
  cases test with
  | compare sp cmp left right =>
    obtain ⟨l,r⟩ := operands loc
    exact Wrapped.compare sp cmp (left.probe (by decide)) (right.probe (by decide))
      (left.runs (by decide) l).1 (right.runs (by decide) r).1 slots fuel

theorem Checked.visit (ok : Checked s h ns ss e w n) (loc : Syntax.Suffix p ss e)
    (live : Live h id ns sc st) (ready : Ready s h id st w.types) (fuel : 6 * n ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey h) st w.types w.names)) := by
  induction ok generalizing st sc p with
  | old prior => exact prior.visit loc live ready fuel
  | done test =>
    have run := test.run loc.nil (live.slots ready) (d := d) (by omega)
    rw [write_under] at run
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ns ss e u v n j tree _ ih =>
    obtain ⟨l,_,_,_,r⟩ := binding_location (b := b) loc
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    obtain ⟨_,_,run,_⟩ := tree.runs l (live.slots fresh.append.1) (d := d) (by omega) (.inl rfl)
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
    | old prior => exact prior.block loc fresh fuel
    | done test =>
      have slots : Scoped s h id (enterBody id h st) w.types w.names :=
        ⟨fresh,fun a _ => (live a.2).2 (by simp)⟩
      apply slots.group
      intro u available
      exact test.run loc.nil ⟨available.1,fun a mem => ⟨by simp,fun _ => available.2 a mem⟩⟩ fuel

theorem seen_order {l r u v} (saved : Seen id cx (order depth l r u v)) :
    Seen id cx u ∧ Seen id cx v := by
  unfold order at saved
  split at saved
  · exact saved.seq.symm
  · exact saved.seq

theorem Trace.translate (tree : Trace s h ns depth e w flat n) {id : Nat} :
    ∀ {Γ cx}, VisibleAt h ns Γ cx → NamedLt.Plain cx.st → Scalar s id cx.st →
      Syntax.Located outer e → (∀ p, Syntax.Inside outer p → bvAt cx p = none) →
      Available id cx e w flat → ∀ fuel, 3 * n ≤ fuel →
      ∃ t : Tm .empty Γ .int, tr fuel .empty Γ cx e = .ok ⟨.int,t⟩ := by
  induction tree with
  | base old => exact fun env plain scalar ok safe saved => old.translate env plain scalar ok safe saved
  | group _ _ _ ih =>
    intro Γ cx env plain scalar loc safe saved fuel depth
    obtain all | ⟨⟨_,bad⟩,_⟩ := saved
    case inr => contradiction
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨t,run⟩ := ih env plain scalar loc.group safe (.inl all.tail) j (by omega)
    refine ⟨t,?_⟩
    rw [tr,plain.want]
    change trBlock (j+1) .empty Γ cx [] _ = _
    rw [trBlock.eq_def]
    exact run
  | @pair _ l r u v lf rf a b op sp arith single left right il ir
  | @more _ l r u v lf rf a b op sp arith single left right il ir =>
    intro Γ cx env plain scalar ok safe saved fuel depth
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands ok
    have hits : Available id cx l u lf ∧ Seen id cx v := by
      first
      | have both : Seen id cx u ∧ Seen id cx v := by
          rcases saved with all | ⟨_,flat⟩
          · exact seen_order all.tail
          · unfold start at flat
            split at flat
            · exact flat.seq
            · exact seen_order flat
        exact ⟨.inl both.1,both.2⟩
      | have both : Seen id cx (lf.thenWrite v) := saved.elim (fun h => h.tail) And.right
        exact ⟨.inr ⟨⟨_,single⟩,both.seq.1⟩,both.seq.2⟩
    obtain ⟨j,rhs⟩ := ir env plain scalar b safe (.inl hits.2) d (by omega)
    rcases arith with rfl | rfl
    · obtain ⟨i,lhs⟩ := il env plain scalar a safe hits.1 d (by omega)
      refine ⟨Tm.add i j,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .add l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨i,lhs⟩ := il env plain scalar a safe hits.1 (d+1) (by omega)
      refine ⟨Tm.sub i j,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .sub l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

theorem Test.translate (test : Test s h ns e w n)
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (ok : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx w) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, tr fuel .empty Γ cx e = .ok ⟨.bool,t⟩ := by
  cases test with
  | @compare l r u v lf rf a b op sp cmp left right =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands ok
    obtain ⟨hl,hr⟩ := seen_order saved.tail
    obtain ⟨j,rhs⟩ := right.translate env plain scalar b safe (.inl hr) d (by omega)
    rcases cmp with rfl | rfl
    · obtain ⟨i,lhs⟩ := left.translate env plain scalar a safe (.inl hl) d (by omega)
      refine ⟨Tm.lt i j,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .lt l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨i,lhs⟩ := left.translate env plain scalar a safe (.inl hl) (d+1) (by omega)
      refine ⟨Tm.eq i j,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .eq l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

theorem Checked.translate (ok : Checked s h ns ss e w n)
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (sub : Syntax.Inside outer p) (loc : Syntax.Suffix p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx w)
    (fuel : Nat) (depth : 3 * n + 1 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | old prior => exact prior.translate env plain scalar sub loc safe saved fuel depth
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

theorem advance_of (shape : h.2.body = .mk ss e outer)
    (bounds : Syntax.Placed h.2 → Fits h.2.span w)
    (check : ∀ {p}, Syntax.Suffix p ss e →
      Ready s h id (enterBody id h st) w.types → ∀ {d}, 6 * n ≤ d →
      (blockAt (d+3+1) (.mk ss e outer) (some .bool)).run (enterBody id h st) =
        .ok ({ty := .bool},write id (headerKey h) (enterBody id h st) w.types w.names))
    (kind : h.2.kind = .fn) (lim : n ≤ 272) (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st)
    (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finishParams w.types w.names id h st) ∧
      LoopReady s id hs (finishParams w.types w.names id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨bounds,paths⟩ := bounds placed
  obtain ⟨_,_,loc⟩ := placed.suffix shape
  let t := enterBody id h st
  have fresh : Ready s h id t w.types :=
    ⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      bounds.unique,fun a m => ready.fresh (.head _) (bounds.inside a m)⟩
  have checked := check loc fresh (d := 99996) (by omega)
  refine ⟨?_,written_suffix ready bounds.inside paths.1⟩
  have run : (checkBody id h.2).run t =
      .ok ((),write id (headerKey h) t w.types w.names) := by
    simp only [checkBody,kind,Check.block,shape,StateT.run_bind]
    rw [show checkDepth = 99996 + 3 + 1 from rfl,checked]
    rfl
  rw [bodyLoop_cons ready.scope sig hit,run]
  rfl

theorem Checked.advance (ok : Checked s h [] ss e w n) (shape : h.2.body = .mk ss e outer)
    (kind : h.2.kind = .fn) (lim : n ≤ 272) (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st)
    (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finishParams w.types w.names id h st) ∧
      LoopReady s id hs (finishParams w.types w.names id h st) := by
  exact advance_of shape (ok.bounds shape)
    (fun {_} loc fresh {_} fuel => ok.block loc fresh fuel) kind lim ready scalar ds

theorem predicate_of (shape : h.2.body = .mk ss e outer)
    (bounds : Syntax.Placed h.2 → Fits h.2.span w)
    (translate : ∀ {Γ cx}, VisibleAt h [] Γ cx → NamedLt.Plain cx.st → Scalar s id cx.st →
      ∀ {p}, Syntax.Inside h.2.span p → Syntax.Suffix p ss e →
      (∀ p, Syntax.Inside h.2.span p → bvAt cx p = none) → Seen id cx w →
      ∀ fuel, 3 * n + 1 ≤ fuel →
      ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩)
    (lim : n ≤ 272) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams w.types w.names id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨bounds,paths⟩ := bounds placed
  obtain ⟨_,sub,loc⟩ := placed.suffix shape
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  obtain ⟨t,run⟩ := translate (Scope.origin h last)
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

theorem Checked.predicate (ok : Checked s h [] ss e w n) (shape : h.2.body = .mk ss e outer)
    (lim : n ≤ 272) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams w.types w.names id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  exact predicate_of shape (ok.bounds shape)
    (fun {_ _} env plain scalar {_} sub loc => ok.translate env plain scalar sub loc)
    lim ready body plain scalar arity

end Pipeline.Surface.Tr.Fragment.Wrapped
