import Pipeline.Surface.Tr.FragmentSortedNumber
import Pipeline.Surface.Tr.FragmentGuardScan

/-! # Experimental F0019 / #248, typed sequences in both guard and operand scopes -/

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open Series (Info Parse FitsSize flag test both)
open DualTail (Context empty)
open CompareGuards (view)
open BoolTail.ByLookup (Direct Flat)
open Scope (Seen)
open Capture (at_int)

variable {s : Schema} {h : Header} {ρ : Context} {ss : List SStmt} {st : St}
  {e l r : SExpr} {a u v : Info} {p sp outer : Span} {id : Nat}

def Initializers.finish (I : Initializers) : Parse := fun ρ e => match e with
  | .mk (.binary .and (.mk (.path ⟨[x],path⟩) ref) (.mk (.binary .lt l r) sp)) root =>
    if x.text ∈ ρ .flag then do
      return both ⟨x,path,ref⟩ root (test sp l r (← I.number 15 ρ l) (← I.number 15 ρ r))
    else none
  | _ => none

def finish := basic.finish

def guardInfo (root : Span) (a : Info) : Info :=
  ⟨a.marks.mark root .flag,⟨[],[]⟩,a.height+1⟩

def Initializers.inspectWith (I : Initializers) (exit : Parse) : SExpr → Option Info
  | .mk (.block (.mk (stmt :: ss) e _)) sp =>
    (I.walk (I.number 16) exit empty (stmt :: ss) e).map (guardInfo sp)
  | _ => none

def Initializers.inspect (I : Initializers) := I.inspectWith I.finish

def inspect := basic.inspect

inductive Guard : SExpr → Info → Prop where
  | block {stmt ss e a} (body sp : Span) (tree : Line .flag empty (stmt :: ss) e a) :
      Guard (.mk (.block (.mk (stmt :: ss) e body)) sp) (guardInfo sp a)

theorem compareAt {op : _root_.Surface.BinaryOp} (kind : op = .lt ∨ op = .eq)
    (left : Numeric 15 ρ l u) (right : Numeric 15 ρ r v)
    (loc : Syntax.Located p (.mk (.binary op l r) sp)) :
    Direct s (view h) (Fusion.access h ρ) (.mk (.binary op l r) sp)
      (test sp l r u v).marks (test sp l r u v).height := by
  intro st id d want slots fuel ctx
  simp only [test] at fuel
  obtain ⟨a,b⟩ := operands loc
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  obtain ⟨_,_,_,_,pair⟩ := Wrapped.check_pair (d := d) (left.probe (by decide))
    (right.probe (by decide)) (left.runs a).1 (right.runs b).1 slots.mark.2 (by omega)
  apply fresh_bool_step slots.mark.1 (by simp [Expr.k]) ctx
  rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
  simp only [Expr.k]
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  rcases kind with rfl | rfl <;> rw [binaryAt,defaultBinaryAt] <;> try solve | simp
  all_goals
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,StateT.run_bind,pair,ok_bind]
    rw [binaryValuesAt]
    rfl

theorem comparison (left : Numeric 15 ρ l u) (right : Numeric 15 ρ r v)
    (loc : Syntax.Located p (.mk (.binary .lt l r) sp)) :
    Direct s (view h) (Fusion.access h ρ) (.mk (.binary .lt l r) sp)
      (test sp l r u v).marks (test sp l r u v).height :=
  compareAt (.inl rfl) left right loc

/-- The same comparison is checked directly as an initializer and as
the right operand of a guard. Both use the recorded pair order but
translate the operands in source order. -/
theorem compareValue {op : _root_.Surface.BinaryOp} (sp : Span) (kind : op = .lt ∨ op = .eq)
    (left : Numeric 15 ρ l u) (right : Numeric 15 ρ r v) :
    Value .flag ρ (.mk (.binary op l r) sp) (test sp l r u v) where
  size := by
    intro s m depth env want t run
    cases depth with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,a,b,_,eq,_⟩ := Operands.sizes_of run
      have i := left.size a
      have j := right.size b
      simp [test,eq,node]; omega
  range := by
    intro p loc
    obtain ⟨a,b⟩ := operands loc
    exact (Wrapped.fits_order (depth := 15) loc (left.ranges a).1 (right.ranges b).1 .flag).1
  run := fun loc slots fuel ctx => ⟨none,none,(compareAt kind left right loc slots fuel ctx).1⟩
  translate := by
    intro s h id Γ cx outer env plain scalar loc safe saved fuel depth
    simp only [test] at depth
    obtain ⟨a,b⟩ := operands loc
    obtain ⟨hl,hr⟩ := Wrapped.seen_order saved.tail
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨n,nrun⟩ := right.direct.translate env plain scalar b safe hr j (by omega)
    rcases kind with rfl | rfl
    · obtain ⟨m,mrun⟩ := left.direct.translate env plain scalar a safe hl j (by omega)
      refine ⟨Tm.lt m n,?_⟩
      rw [tr,plain.want]
      change trBinary (j+2) .empty Γ cx .lt l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),at_int j mrun,at_int j nrun]
      rfl
    · obtain ⟨m,mrun⟩ := left.direct.translate env plain scalar a safe hl (j+1) (by omega)
      refine ⟨Tm.eq m n,?_⟩
      rw [tr,plain.want]
      change trBinary (j+2) .empty Γ cx .eq l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),mrun,Bind.bind,Except.bind,DualTail.target,at_int j nrun]
      rfl

theorem lessThan (sp : Span) (left : Numeric 15 ρ l u) (right : Numeric 15 ρ r v) :
    Value .flag ρ (.mk (.binary .lt l r) sp) (test sp l r u v) :=
  compareValue sp (.inl rfl) left right

theorem result (x : LocalRef) (root sp : Span) (hit : x.use.text ∈ ρ .flag)
    (left : Numeric 15 ρ l u) (right : Numeric 15 ρ r v) :
    Value .flag ρ (.mk (.binary .and x.name (.mk (.binary .lt l r) sp)) root)
      (both x root (test sp l r u v)) where
  size := by
    intro s m depth env want t run
    cases depth with
    | zero => contradiction
    | succ depth =>
      obtain ⟨_,_,_,_,_,more,_,size,_⟩ := Operands.sizes_of run
      have sub := (lessThan sp left right).size more
      simp [Series.both,test,size,node] at sub ⊢
      omega
  range := by
    intro p loc
    obtain ⟨path,cmp⟩ := operands loc
    have lhs := ((Fusion.Formula.path x hit).ranges path).2
    have rhs := (lessThan sp left right).range cmp
    exact (pair_fit loc lhs rhs .flag).2
  run := by
    intro p s h st id d want loc slots fuel ctx
    obtain ⟨path,cmp⟩ := operands loc
    have lhs : Flat s (view h) (Fusion.access h ρ) x.name (flag x) 1 :=
      ((Fusion.Formula.path x hit).runs (s := s) (h := h) (by decide) path).2
    exact ⟨none,none,((BoolTail.ByLookup.conjunction root lhs (comparison left right cmp)).1 slots fuel ctx).1⟩
  translate := by
    intro s h id Γ cx outer env plain scalar loc safe saved fuel depth
    simp only [Series.both,test] at depth
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨path,cmp⟩ := operands loc
    obtain ⟨sl,sr⟩ := saved.tail.seq
    obtain ⟨i,lhs⟩ := (FlagTail.Use.path x hit).translate (env.locals .flag) plain sl d (by omega)
    obtain ⟨t,rhs⟩ := (lessThan sp left right).translate env plain scalar cmp safe sr d (by
      simp only [test]; omega)
    refine ⟨Tm.and i t,?_⟩
    rw [tr,plain.want]
    change trBinary (d+2) .empty Γ cx .and x.name (.mk (.binary .lt l r) sp) = _
    rw [trBinary]
    simp only [safe _ (within path),safe _ (within cmp),BoolTail.atBool lhs,BoolTail.atBool rhs]
    rfl

include s h in
theorem Initializers.finish_sound {I : Initializers} (run : I.finish ρ e = some a) : Value .flag ρ e a := by
  unfold Initializers.finish at run
  split at run <;> try contradiction
  rename_i x path ref l r sp root
  split at run <;> try contradiction
  rename_i hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,left,_,right,rfl⟩ := run
  exact result ⟨x,path,ref⟩ root sp hit (Initializers.number_sound (I := I) (s := s) (h := h) (by decide) left)
    (Initializers.number_sound (I := I) (s := s) (h := h) (by decide) right)

include s h in
theorem Initializers.inspectWith_sound {I : Initializers} {exit : Parse}
    (last : ∀ {ρ e a}, exit ρ e = some a → Value .flag ρ e a)
    (run : I.inspectWith exit e = some a) : Guard e a := by
  rw [Initializers.inspectWith.eq_def] at run
  split at run <;> try contradiction
  obtain ⟨_,t,rfl⟩ := Option.map_eq_some_iff.mp run
  exact .block _ _ (Initializers.walk_sound (fun ok => (Initializers.number_sound (I := I) (s := s) (h := h) (by decide) ok).direct)
    last t)

include s h in
theorem Initializers.inspect_sound {I : Initializers} (run : I.inspect e = some a) : Guard e a :=
  Initializers.inspectWith_sound (I := I) (s := s) (h := h)
    (Initializers.finish_sound (I := I) (s := s) (h := h)) run

include s h in
theorem finish_sound (run : finish ρ e = some a) : Value .flag ρ e a := by
  exact Initializers.finish_sound (s := s) (h := h) (I := basic) run

include s h in
theorem inspect_sound (run : inspect e = some a) : Guard e a := by
  exact Initializers.inspect_sound (s := s) (h := h) (I := basic) run

theorem Guard.size (ok : Guard e a) : FitsSize e a := by
  cases ok with | block _ _ tree =>
  intro s m depth env want t run
  obtain ⟨_,_,_,scan,_,size⟩ := Nested.inner_input_at run
  have bound := tree.size scan
  simp [guardInfo,size] at bound ⊢
  omega

theorem Guard.range (ok : Guard e a) (loc : Syntax.Located p e) : Fits e.sp a.marks := by
  cases ok with | block _ _ tree =>
  obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
  have fit := tree.range inside
  exact ⟨Mixed.enclose fit.1 sub (.inr lt),(widen fit sub).2⟩

theorem Guard.consume {q c ty outer} (ok : Guard c a) (small : a.height ≤ 256)
    (loc : Syntax.Located p c) (ready : Ready s h id st a.marks.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run
        (write id (headerKey h) st a.marks.types a.marks.names) := by
  cases ok with | @block stmt ss e a body sp tree =>
  obtain ⟨_,_,_,_,inside⟩ := loc.suffix
  apply LocalGuards.Leaves.consumeBlock (w := a.marks)
  refine (LocalGuards.Leaves.popVisit (w := a.marks)
    (d := 99991) ?_ (IntLet.under ready []) has).1
  intro fresh
  simp only [guardInfo] at small
  exact tree.visit inside (fun _ _ => ⟨by simp [LinkTail.access,empty],by simp [empty],
    fun _ bad => by contradiction⟩) fresh (by omega) (.inr rfl)

theorem Guard.render (ok : Guard e a) (loc : Syntax.Located p e)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain st) (scalar : Scalar s id st)
    (safe : ∀ q, Syntax.Inside p q → bvAt (NamedLt.bound h st) q = none)
    (seen : Seen id (NamedLt.bound h st) a.marks) {d : Nat} (room : 3 * a.height ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h st) e = .ok ⟨.bool,t⟩ := by
  cases ok with | @block stmt ss e a body sp tree =>
  obtain ⟨_,_,sub,_,inside⟩ := loc.suffix
  have visible := Scope.origin (view h) st
  rw [CompareGuards.context has] at visible
  let cx := NamedLt.bound h st
  have env : DualTail.Env h empty (Model.selfTy .int) cx := ⟨visible,by simp [empty]⟩
  have state : cx.st = st := (Witness.Action.context_frame true h st).1
  have no : NamedLt.Plain cx.st := by rw [state]; exact plain
  have concrete : Scalar s id cx.st := by rw [state]; exact scalar
  simp only [guardInfo] at room
  obtain ⟨k,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  obtain ⟨t,run⟩ := tree.translate env no concrete (loc.span.trans sub) inside safe seen.tail k (by omega)
  refine ⟨t,?_⟩
  rw [tr,no.want]
  exact run

/-- Both block scanners use the same prefix traversal. Only the
Boolean expression checked in the final lexical scope changes. -/
def Initializers.scanWith (I : Initializers) (exit : Parse)
    (last : ∀ (_s : Schema) (_h : Header) {ρ e a}, exit ρ e = some a → Value .flag ρ e a) :
    Series.Scanner where
  inspect := I.inspectWith exit
  size := fun s h {_ _} ok => (Initializers.inspectWith_sound (I := I) (s := s) (h := h) (last s h) ok).size
  range := fun s h {_ _ _} ok => (Initializers.inspectWith_sound (I := I) (s := s) (h := h) (last s h) ok).range
  consume := by
    intro q c ty outer a p s h id st ss e ok
    exact (Initializers.inspectWith_sound (I := I) (s := s) (h := h) (last s h) ok).consume
  render := by
    intro e a p h st s id d ok loc has plain scalar safe seen room
    exact (Initializers.inspectWith_sound (I := I) (s := s) (h := h) (last s h) ok).render loc has plain scalar safe seen room

def Initializers.scanner (I : Initializers) : Series.Scanner :=
  I.scanWith I.finish (fun s h => Initializers.finish_sound (I := I) (s := s) (h := h))

def scanner := basic.scanner

end Pipeline.Surface.Tr.Fragment.Sorted
