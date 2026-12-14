import Pipeline.Surface.Tr.FragmentSorted

/-! # Experimental F0019 / #248, recursive numeric operands under a mixed scope -/

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)
open Series (Info Parse FitsSize cons combine)
open DualTail (Context)
open CompareGuards (view)
open Scope (Available)
open Capture (at_int)

/-- Atoms use the existing numeric syntax. Descend through addition,
subtraction and blocks, including all initializer positions. -/
def Initializers.number (I : Initializers) : Nat → Parse
  | 0 => fun _ _ => none
  | d+1 => fun ρ e => match e with
    | .mk (.block (.mk ss e _)) sp => (I.walk (I.number d) (I.number d) ρ ss e).map (Series.enclose sp)
    | .mk (.binary .add l r) sp => do
      return combine d .add sp l r (← I.number d ρ l) (← I.number d ρ r)
    | .mk (.binary .sub l r) sp => do
      return combine d .sub sp l r (← I.number d ρ l) (← I.number d ρ r)
    | _ => Series.number (d+1) ρ e

def number := basic.number

structure Numeric (d : Nat) (ρ : Context) (e : SExpr) (a : Info) : Prop where
  size : FitsSize e a
  ranges : ∀ {p}, Syntax.Located p e → Fits e.sp a.marks ∧ Fits e.sp a.flat
  probeAt : ∀ {h st id depth}, Lookup.Present (Fusion.access h ρ) id st a.marks → d ≤ depth →
    (needsContextAt depth e).run st = .ok (Fragment.needsContext d e,st) ∧ untypedLiteral e = literalForm e
  runs : ∀ {p s h}, Syntax.Located p e →
    Lookup.Run (Fusion.access h ρ) s (view h) e a.marks a.height ∧
    Lookup.Flat (Fusion.access h ρ) s (view h) e a.flat a.height
  translate : ∀ {s h id Γ cx outer}, DualTail.Env h ρ Γ cx → NamedLt.Plain cx.st →
    Scalar s id cx.st → Syntax.Located outer e → (∀ p, Syntax.Inside outer p → bvAt cx p = none) →
    Available id cx e a.marks a.flat → ∀ fuel, 3 * a.height ≤ fuel →
    ∃ t : Tm .empty Γ .int, tr fuel .empty Γ cx e = .ok ⟨.int,t⟩

/-- The checker may require an invariant on the current state and
translation a fact about the final context. Both modes share the same
probe, height, direct writes and left-chain writes. -/
structure NumericIf (P : St → Prop) (Q : Cx → Prop) (d : Nat) (ρ : Context) (e : SExpr) (a : Info) : Prop where
  size : FitsSize e a
  ranges : ∀ {p}, Syntax.Located p e → Fits e.sp a.marks ∧ Fits e.sp a.flat
  probeAt : ∀ {h st id depth}, Lookup.Present (Fusion.access h ρ) id st a.marks → d ≤ depth →
    (needsContextAt depth e).run st = .ok (Fragment.needsContext d e,st) ∧ untypedLiteral e = literalForm e
  runs : ∀ {p s h}, Syntax.Located p e →
    Lookup.RunIf P (Fusion.access h ρ) s (view h) e a.marks a.height ∧
    Lookup.FlatIf P (Fusion.access h ρ) s (view h) e a.flat a.height
  translate : ∀ {s h id Γ cx outer}, DualTail.Env h ρ Γ cx → Q cx → NamedLt.Plain cx.st →
    Scalar s id cx.st → Syntax.Located outer e → (∀ p, Syntax.Inside outer p → bvAt cx p = none) →
    Available id cx e a.marks a.flat → ∀ fuel, 3 * a.height ≤ fuel →
    ∃ t : Tm .empty Γ .int, tr fuel .empty Γ cx e = .ok ⟨.int,t⟩

variable {s : Schema} {h : Header} {ρ : Context} {ss : List SStmt}
  {e l r : SExpr} {a u v : Info} {d : Nat}

variable {P : St → Prop} {Q : Cx → Prop}

theorem Numeric.restrict (n : Numeric d ρ e a) (P : St → Prop) (Q : Cx → Prop) :
    NumericIf P Q d ρ e a where
  size := n.size
  ranges := n.ranges
  probeAt := n.probeAt
  runs loc := ⟨fun slots _ => (n.runs loc).1 slots,
    fun {_} k same {_ _ _} slots _ => (n.runs loc).2 k same slots⟩
  translate env _ := n.translate env

theorem NumericIf.forget (n : NumericIf (fun _ => True) (fun _ => True) d ρ e a) :
    Numeric d ρ e a where
  size := n.size
  ranges := n.ranges
  probeAt := n.probeAt
  runs loc := ⟨fun slots => (n.runs loc).1 slots trivial,
    fun {_} k same {_ _ _} slots => (n.runs loc).2 k same slots trivial⟩
  translate env := n.translate env trivial

theorem NumericIf.probe (n : NumericIf P Q d ρ e a) (lim : d ≤ 16) :
    Wrapped.Probe (Fusion.access h ρ) d e a.marks :=
  fun seen => n.probeAt seen (by unfold checkDepth; omega)

theorem Numeric.direct (n : Numeric d ρ e a) : Value .num ρ e a where
  size := n.size
  range loc := (n.ranges loc).1
  run loc slots fuel ctx := by
    obtain ⟨_,_,run,_⟩ := (n.runs loc).1 slots fuel ctx
    exact ⟨_,_,run⟩
  translate env plain scalar loc safe saved := n.translate env plain scalar loc safe (.inl saved)

theorem Numeric.probe (n : Numeric d ρ e a) (lim : d ≤ 16) :
    Wrapped.Probe (Fusion.access h ρ) d e a.marks :=
  fun seen => n.probeAt seen (by unfold checkDepth; omega)

include s h in
theorem Numeric.old (n : Series.Operand d ρ e a) (lim : d ≤ 16) : Numeric d ρ e a where
  size := n.size
  ranges loc := (n.trace (s := s) (h := h)).ranges loc
  probeAt seen := (n.trace (s := s)).probeAt (fun p m => (seen p m).2)
  runs := by
    intro p s h loc
    obtain ⟨run,flat⟩ := (n.trace (s := s) (h := view h)).runs lim loc
    exact ⟨fun slots => run ⟨slots.1,fun p m => (slots.2 p m).2⟩,
      fun {_} op same {_ _ _} slots => flat op same ⟨slots.1,fun p m => (slots.2 p m).2⟩⟩
  translate env := n.trace.translate env.numbers

/-- For mixed lexical lookups entering the empty scope preserves the child's literal flags. The
outer span gets its own type write after the child completes. -/
theorem group_runsIf (enterScope : ∀ {st}, P st → P (inScope [] st))
    {ρ : Context} {w : Writes} {n : Nat} (body sp : Span)
    (child : Lookup.RunIf P (Fusion.access h ρ) s h e w n) :
    Lookup.RunIf P (Fusion.access h ρ) s h (.mk (.block (.mk [] e body)) sp) (w.mark sp .number) (n+1) := by
  intro st id d want slots inv depth ctx
  obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
  obtain ⟨here,rest⟩ := slots.mark
  obtain ⟨lit,negLit,run,_⟩ :=
    child (st := inScope [] st) (d := d) ⟨under rest.1 _,rest.2⟩ (enterScope inv) (by omega) ctx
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

theorem group_runs {ρ : Context} {w : Writes} {n : Nat} (body sp : Span)
    (child : Lookup.Run (Fusion.access h ρ) s h e w n) :
    Lookup.Run (Fusion.access h ρ) s h (.mk (.block (.mk [] e body)) sp) (w.mark sp .number) (n+1) :=
  fun slots => group_runsIf (P := fun _ => True) (fun _ => trivial) body sp
    (fun slots _ => child slots) slots trivial

theorem Line.enclosed {body sp} (ok : Line .num ρ ss e a) :
    FitsSize (.mk (.block (.mk ss e body)) sp) (Series.enclose sp a) := by
  intro s m depth env want t run
  cases depth with
  | zero => contradiction
  | succ depth =>
    rw [expr] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨_,scan,rfl⟩ := run
    have len := ok.size (s := s) (m := m) (depth := depth)
      (env := env) (want := want) (sizes := []) scan
    simp [Series.enclose,node] at len ⊢
    omega

theorem Numeric.block {st body sp} (ok : Line .num ρ (st :: ss) e a) :
    Numeric (d+1) ρ (.mk (.block (.mk (st :: ss) e body)) sp) (Series.enclose sp a) where
  size := ok.enclosed
  ranges := by
    intro p loc
    obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
    exact ⟨Nested.enclose (ok.range inside) sub lt,⟨by simp [Series.enclose],
      by simp [Series.enclose,Distinct]⟩,by simp [Series.enclose,LocalRange]⟩
  probeAt := by
    intro h t id depth reads enough
    cases depth <;> first | contradiction | exact ⟨rfl,rfl⟩
  runs := by
    intro p s h loc
    obtain ⟨_,_,_,_,inside⟩ := loc.suffix
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id fuel want slots room ctx
    simp only [Series.enclose] at room
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+4 := ⟨fuel-4,by omega⟩
    obtain ⟨here,fresh⟩ := slots.mark
    obtain ⟨_,visited⟩ := ok.visit inside (sc := []) fresh.2 fresh.1 (d := j) (by omega) ctx
    exact ⟨none,none,(Nested.block_runs (b := body) here ctx visited).1⟩
  translate := by
    intro s h id Γ cx outer env plain scalar loc safe saved fuel depth
    obtain seen | ⟨⟨_,bad⟩,_⟩ := saved
    case inr => contradiction
    simp only [Series.enclose] at depth
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨_,_,sub,_,inside⟩ := loc.suffix
    obtain ⟨x,visited⟩ := ok.translate env plain scalar (loc.span.trans sub) inside safe seen.tail j (by omega)
    refine ⟨x,?_⟩
    rw [tr,plain.want]
    exact visited

theorem NumericIf.group (enterScope : ∀ {st}, P st → P (inScope [] st))
    {body sp} (n : NumericIf P Q d ρ e a) :
    NumericIf P Q (d+1) ρ (.mk (.block (.mk [] e body)) sp) (Series.enclose sp a) where
  size := by
    intro s m depth env want t run
    cases depth with
    | zero => contradiction
    | succ =>
      rw [expr] at run
      simp only [Fragment.block,List.forIn_nil,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,
        pure,Option.some.injEq] at run
      obtain ⟨_,⟨_,sub,rfl⟩,rfl⟩ := run
      have bound := n.size sub
      simp [Series.enclose,node]; omega
  ranges := by
    intro p loc
    cases e
    have sub := loc.tight.group.span
    have fit := (n.ranges loc.group).1
    exact ⟨⟨Mixed.enclose fit.1 sub (.inr loc.group_end),(widen fit sub).2⟩,⟨by simp [Series.enclose],
      by simp [Series.enclose,Distinct]⟩,by simp [Series.enclose,LocalRange]⟩
  probeAt := by
    intro h st id depth seen enough
    cases depth with
    | zero => contradiction
    | succ => exact ⟨(n.probeAt seen (by omega)).1,rfl⟩
  runs loc := ⟨group_runsIf (P := P) enterScope body sp (n.runs loc.group).1,fun _ bad => by contradiction⟩
  translate := by
    intro s h id Γ cx outer env inv plain scalar loc safe saved fuel depth
    obtain all | ⟨⟨_,bad⟩,_⟩ := saved
    case inr => contradiction
    simp only [Series.enclose] at depth
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨t,run⟩ := n.translate env inv plain scalar loc.group safe (.inl all.tail) j (by omega)
    refine ⟨t,?_⟩
    rw [tr,plain.want]
    change trBlock (j+1) .empty Γ cx [] _ = _
    rw [trBlock.eq_def]
    exact run

theorem Numeric.group {body sp} (n : Numeric d ρ e a) :
    Numeric (d+1) ρ (.mk (.block (.mk [] e body)) sp) (Series.enclose sp a) :=
  (NumericIf.group (P := fun _ => True) (Q := fun _ => True) (fun _ => trivial)
    (n.restrict _ _)).forget

theorem NumericIf.pair (keep : ∀ {st}, P st → ∀ id key ps xs, P (write id key st ps xs))
    {op : _root_.Surface.BinaryOp} (sp : Span)
    (kind : op = .add ∨ op = .sub) (lim : d ≤ 16)
    (left : NumericIf P Q d ρ l u) (right : NumericIf P Q d ρ r v) :
    NumericIf P Q (d+1) ρ (.mk (.binary op l r) sp) (combine d op sp l r u v) where
  size := by
    intro s m depth env want t run
    cases depth with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,a,b,_,size,_⟩ := Operands.sizes_of run
      have i := left.size a
      have j := right.size b
      simp [combine,size,node]; omega
  ranges := by
    intro p loc
    obtain ⟨a,b⟩ := operands loc
    cases same : leftChain op l <;> simp only [combine,same,Bool.false_eq_true,↓reduceIte]
    · have both := Wrapped.fits_order (depth := d) loc (left.ranges a).1 (right.ranges b).1 .number
      refine ⟨both.1,?_⟩
      unfold Wrapped.start
      split <;> first | exact LocalTail.drop both.2 | exact LocalTail.drop both.1
    · have both := pair_fit loc (left.ranges a).2 (right.ranges b).1 .number
      exact ⟨both.2,LocalTail.drop both.2⟩
  probeAt := by
    intro h st id depth reads enough
    cases depth <;> first | contradiction | exact ⟨rfl,rfl⟩
  runs := by
    intro p s h loc
    obtain ⟨a,b⟩ := operands loc
    obtain ⟨run,flat⟩ := left.runs (s := s) (h := h) a
    have rhs : Lookup.RunIf P _ _ _ _ _ _ := (right.runs (s := s) (h := h) b).1
    cases same : leftChain op l <;> simp only [combine,same,Bool.false_eq_true,↓reduceIte]
    · exact ⟨Wrapped.arithmeticIf keep sp kind same (left.probe lim) (right.probe lim) run rhs,
        Wrapped.first_flatIf keep sp kind same (left.probe lim) (right.probe lim) run rhs⟩
    · have more : Lookup.FlatIf P _ _ _ _ _ _ := Lookup.more_flatIf keep sp kind same flat rhs
      exact ⟨Lookup.longerIf sp kind same more,more⟩
  translate := by
    intro s h id Γ cx outer env inv plain scalar loc safe saved fuel depth
    simp only [combine] at depth
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands loc
    have hits : Available id cx l u.marks u.flat ∧ Scope.Seen id cx v.marks := by
      cases same : leftChain op l <;> simp only [combine,same,Bool.false_eq_true,↓reduceIte] at saved
      · have both : Scope.Seen id cx u.marks ∧ Scope.Seen id cx v.marks := by
          rcases saved with all | ⟨_,flat⟩
          · exact Wrapped.seen_order all.tail
          · unfold Wrapped.start at flat
            split at flat
            · exact flat.seq
            · exact Wrapped.seen_order flat
        exact ⟨.inl both.1,both.2⟩
      · have both : Scope.Seen id cx (u.flat.thenWrite v.marks) := saved.elim (fun h => h.tail) And.right
        exact ⟨.inr ⟨⟨_,same⟩,both.seq.1⟩,both.seq.2⟩
    obtain ⟨y,rhs⟩ := right.translate env inv plain scalar b safe (.inl hits.2) j (by omega)
    rcases kind with rfl | rfl
    · obtain ⟨x,lhs⟩ := left.translate env inv plain scalar a safe hits.1 j (by omega)
      refine ⟨Tm.add x y,?_⟩
      rw [tr,plain.want]
      change trBinary (j+2) .empty Γ cx .add l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),at_int j lhs,at_int j rhs]
      rfl
    · obtain ⟨x,lhs⟩ := left.translate env inv plain scalar a safe hits.1 (j+1) (by omega)
      refine ⟨Tm.sub x y,?_⟩
      rw [tr,plain.want]
      change trBinary (j+2) .empty Γ cx .sub l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),lhs,Bind.bind,Except.bind,at_int j rhs]
      rfl

theorem Numeric.pair {op : _root_.Surface.BinaryOp} (sp : Span)
    (kind : op = .add ∨ op = .sub) (lim : d ≤ 16)
    (left : Numeric d ρ l u) (right : Numeric d ρ r v) :
    Numeric (d+1) ρ (.mk (.binary op l r) sp) (combine d op sp l r u v) :=
  (NumericIf.pair (P := fun _ => True) (Q := fun _ => True)
    (fun _ _ _ _ _ => trivial) sp kind lim (left.restrict _ _) (right.restrict _ _)).forget

include s h in
theorem Initializers.number_sound {I : Initializers} (lim : d ≤ 16) (run : I.number d ρ e = some a) : Numeric d ρ e a := by
  induction d generalizing ρ e a with
  | zero => contradiction
  | succ d ih =>
    have small : d ≤ 16 := by omega
    have direct {ρ e a} (ok : I.number d ρ e = some a) := (ih small ok).direct
    rw [Initializers.number] at run
    dsimp only at run
    split at run
    · rename_i ss e body sp
      obtain ⟨_,sub,rfl⟩ := Option.map_eq_some_iff.mp run
      cases ss with
      | nil => exact (ih small sub).group
      | cons => exact Numeric.block (Initializers.walk_sound direct direct sub)
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,l,_,r,rfl⟩ := run
      exact Numeric.pair _ (.inl rfl) small (ih small l) (ih small r)
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,l,_,r,rfl⟩ := run
      exact Numeric.pair _ (.inr rfl) small (ih small l) (ih small r)
    · exact Numeric.old (s := s) (h := h) (Series.number_sound run) lim

include s h in
theorem number_sound (lim : d ≤ 16) (run : number d ρ e = some a) : Numeric d ρ e a := by
  exact Initializers.number_sound (s := s) (h := h) (I := basic) lim run

end Pipeline.Surface.Tr.Fragment.Sorted
