import Pipeline.Surface.Tr.FragmentJoint

/-! # Experimental F0019 / #248, checking and translating alternating integer scopes -/

namespace Pipeline.Surface.Tr.Fragment.Joint
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)
open Scope (Live VisibleAt Seen)

variable {s : Schema} {h : Header} {hs : List Header} {id d n : Nat} {st last : St}
  {w : Writes} {ns : List String} {ss : List SStmt} {e : SExpr} {p outer : Span}
  {sc : List (String × Check.Ty × Check.Opaque)} {cx : Cx} {Γ : TyEnv}

open Scope (access Available)
open Capture (at_int)
variable {flat : Writes} {k : Place}

theorem Trace.ranges (tree : Trace s h k ns e w flat n) :
    Cases k (∀ {outer}, Syntax.Located outer e → Fits e.sp w ∧ Fits e.sp flat)
      (∀ {outer}, Syntax.Located outer e → Fits e.sp w)
      (fun ss => ∀ {d p}, Syntax.SuffixAt d p ss e → Fits p w) := by
  have empty : ∀ p, Fits p ⟨[],[]⟩ := fun _ => ⟨⟨by simp,by simp [Distinct]⟩,by simp [LocalRange]⟩
  induction tree with
  | base old => exact fun loc => old.ranges loc
  | init old => exact fun loc => old.ranges loc
  | take _ ih => exact fun loc => (ih loc).1
  | block _ _ _ ih =>
    intro outer loc
    obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
    exact ⟨Nested.enclose (ih inside) sub lt,empty _⟩
  | last _ ih =>
    intro d p loc
    exact widen (ih loc.nil) (within loc.nil)
  | step b _ _ il ir =>
    intro d p loc
    obtain ⟨l,_,r,sep,tail⟩ := binding_at (b := b) loc
    exact (il l).concat (ir tail) (within l) r sep
  | pair _ _ _ _ _ il ir =>
    intro outer loc
    obtain ⟨a,b⟩ := operands loc
    have both := pair_fit loc (il a).1 (ir b).1 .number
    refine ⟨both.1,?_⟩
    unfold first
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
    exact (pair_fit loc (left.ranges a).1 (right.ranges b).1 .flag).1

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

theorem Trace.probe (tree : Trace s h .operand ns e w flat n) :
    Lookup.Probe (access h ns) e w := by
  cases tree with
  | base old => exact old.probe
  | _ => exact fun _ => ⟨rfl,rfl⟩

/-- Both arithmetic children start with the same visible bindings.
A statement extends the current frame for its suffix only. The full
block pops that frame and leaves the accumulated writes in place. -/
theorem Trace.runs (tree : Trace s h k ns e w flat n) :
    Cases k (∀ {p}, Syntax.Located p e →
      Lookup.Run (access h ns) s h e w n ∧ Lookup.Flat (access h ns) s h e flat n)
    (∀ {p}, Syntax.Located p e → Lookup.Run (access h ns) s h e w n)
    (fun ss => ∀ {depth p}, Syntax.SuffixAt depth p ss e → ∀ {st id sc d want},
      Ready s h id st w.types → Lookup.Present (access h ns) id (inScope sc st) w →
      6 * n ≤ d → (want = none ∨ want = some .int) →
      ∃ out, (visitAt (d+3) want ss e).run (inScope sc st) =
        .ok ({ty := .int},inScope out (write id (headerKey h) st w.types w.names))) := by
  induction tree with
  | base old => exact fun loc => old.runs loc
  | init old => exact fun loc => old.runs loc
  | take _ ih => exact fun loc => (ih loc).1
  | block body sp _ ih =>
    intro p loc
    obtain ⟨_,_,_,_,inside⟩ := loc.suffix
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id d want slots fuel ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
    obtain ⟨here,fresh⟩ := slots.mark
    obtain ⟨_,visited⟩ := ih inside (sc := []) fresh.1 fresh.2 (d := d) (by omega) ctx
    exact ⟨none,none,(Nested.block_runs (b := body) here ctx visited).1⟩
  | last _ ih =>
    intro depth p loc st id sc d want ready reads fuel ctx
    obtain ⟨_,_,last,_⟩ := (ih loc.nil) ⟨under ready _,reads⟩ fuel ctx
    rw [write_under] at last
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,last]
    rfl
  | @step b ns ss e u v i j _ _ il ir =>
    intro depth p loc st id sc d want ready reads fuel ctx
    obtain ⟨l,_,_,_,r⟩ := binding_at (b := b) loc
    have slots : Lookup.Slots (access h ns) s h id (inScope sc st) (u.thenWrite v) :=
      ⟨under ready _,reads⟩
    obtain ⟨before,after⟩ := slots.seq
    have initRun : Lookup.Run (access h ns) s h b.value u i := il l
    obtain ⟨_,_,init,_⟩ := initRun (d := d) before (by omega) (.inl rfl)
    rw [write_under] at init after
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    obtain ⟨out,rest⟩ := ir r (sc := (b.binder.text,.int,.none) :: sc)
      ((fresh.locals u.names).append.2) (fun a mem => Many.push (after.2 a mem)) (d := d) (by omega) ctx
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact visitAt_cons b init rest
  | pair sp arith single left right il ir =>
    intro p loc
    obtain ⟨l,r⟩ := operands loc
    exact ⟨Lookup.arithmetic sp arith single left.probe right.probe (il l).1 (ir r).1,
      Lookup.first_flat sp arith single left.probe right.probe (il l).1 (ir r).1⟩
  | more sp arith same _ _ il ir =>
    intro p loc
    obtain ⟨l,r⟩ := operands loc
    have flat : Lookup.Flat (access h _) s h _ _ _ := Lookup.more_flat sp arith same (il l).2 (ir r).1
    exact ⟨Lookup.longer sp arith same flat,flat⟩

/-- The whole operand, even when it contains several nested blocks,
returns the complete incoming body. Its recorded writes remain available
to the translator. No hypothesis on a checker run is required. -/
theorem Trace.lookups (tree : Trace s h .operand ns e w flat n)
    (loc : Syntax.Located p e) (slots : Lookup.Slots (access h ns) s h id st w)
    (fuel : 6 * n ≤ d) {want : Option Check.Ty} (ctx : want = none ∨ want = some .int) :
    let after := write id (headerKey h) st w.types w.names
    ∃ lit negLit,
      (exprAt (d+3) e want).run st = .ok ({ty := .int,lit,negLit},after) ∧
      (exprInnerAt (d+2) e want).run st = .ok ({ty := .int,lit,negLit},after) ∧
      after.body = st.body ∧ ∀ x, (Check.lookup x).run after =
        .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  intro after
  obtain ⟨lit,negLit,outer,inner⟩ := (tree.runs loc).1 slots fuel ctx
  have same : after.body = st.body :=
    (frame _ _ _ _).2.2.2.2.trans (local_frame _ _ _).2.2.1
  refine ⟨lit,negLit,outer,inner,same,fun x => ?_⟩
  simp only [Check.lookup,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,same]
  rfl

theorem Test.run (test : Test s h ns e w n) (loc : Syntax.Located p e)
    (slots : Lookup.Slots (access h ns) s h id st w) (fuel : 6 * n ≤ d) :
    (exprAt (d+3) e (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st w.types w.names) := by
  cases test with
  | compare sp cmp left right =>
    obtain ⟨l,r⟩ := operands loc
    exact Lookup.compare sp cmp left.probe right.probe
      (left.runs l).1 (right.runs r).1 slots fuel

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

/-- A value uses all of its own recordings. Only an operand can
receive the reduced set of marks for a flattened left chain. -/
theorem Trace.translate (tree : Trace s h k ns e w flat n) {id : Nat} :
    Cases k (∀ {Γ cx}, VisibleAt h ns Γ cx → NamedLt.Plain cx.st → Scalar s id cx.st →
      Syntax.Located outer e → (∀ p, Syntax.Inside outer p → bvAt cx p = none) →
      Available id cx e w flat → ∀ fuel, 3 * n ≤ fuel →
      ∃ t : Tm .empty Γ .int, tr fuel .empty Γ cx e = .ok ⟨.int,t⟩)
    (∀ {Γ cx}, VisibleAt h ns Γ cx → NamedLt.Plain cx.st → Scalar s id cx.st →
      Syntax.Located outer e → (∀ p, Syntax.Inside outer p → bvAt cx p = none) →
      Seen id cx w → ∀ fuel, 3 * n ≤ fuel →
      ∃ t : Tm .empty Γ .int, tr fuel .empty Γ cx e = .ok ⟨.int,t⟩)
    (fun ss => ∀ {Γ cx}, VisibleAt h ns Γ cx → NamedLt.Plain cx.st → Scalar s id cx.st →
      ∀ {d p}, Syntax.Inside outer p → Syntax.SuffixAt d p ss e →
      (∀ p, Syntax.Inside outer p → bvAt cx p = none) → Seen id cx w →
      ∀ fuel, 3 * n + 1 ≤ fuel →
      ∃ t : Tm .empty Γ .int, trBlock fuel .empty Γ cx ss e = .ok ⟨.int,t⟩) := by
  induction tree with
  | base old | init old =>
    intro Γ cx env plain scalar ok safe saved fuel depth
    exact old.translate env plain scalar ok safe saved fuel depth
  | take _ ih =>
    intro Γ cx env plain scalar ok safe saved fuel depth
    exact ih env plain scalar ok safe (.inl saved) fuel depth
  | block body sp _ ih =>
    intro Γ cx env plain scalar ok safe saved fuel depth
    obtain seen | ⟨⟨_,bad⟩,_⟩ := saved
    case inr => contradiction
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨_,_,sub,_,inside⟩ := ok.suffix
    obtain ⟨x,visited⟩ := ih env plain scalar (ok.span.trans sub) inside safe seen.tail j (by omega)
    refine ⟨x,?_⟩
    rw [tr,plain.want]
    exact visited
  | last _ ih =>
    intro Γ cx env plain scalar d p sub loc safe saved fuel depth
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨x,run⟩ := ih env plain scalar (raiseLoc sub loc.nil) safe saved j (by omega)
    refine ⟨x,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b _ _ il ir =>
    intro Γ cx env plain scalar d p sub loc safe saved fuel depth
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,inside,_,r⟩ := binding_at (b := b) loc
    obtain ⟨i,run⟩ := il env plain scalar (raiseLoc sub l) safe saved.seq.1 j (by omega)
    obtain ⟨t,tail⟩ := ir (env.push b.binder.text) plain scalar (sub.trans inside) r safe
      saved.seq.2 (j+1) (by omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl
  | @pair _ l r u v lf rf a b op sp arith single left right il ir
  | @more _ l r u v lf rf a b op sp arith single left right il ir =>
    intro Γ cx env plain scalar ok safe saved fuel depth
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands ok
    have hits : Available id cx l u lf ∧ Seen id cx v := by
      first
      | have both : Seen id cx u ∧ Seen id cx v := by
          rcases saved with all | ⟨_,flat⟩
          · exact all.tail.pair
          · unfold first at flat
            split at flat
            · exact flat.seq
            · exact flat.pair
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
    obtain ⟨hl,hr⟩ := saved.tail.pair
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

end Pipeline.Surface.Tr.Fragment.Joint
