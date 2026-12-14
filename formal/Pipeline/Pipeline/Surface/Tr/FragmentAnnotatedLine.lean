import Pipeline.Surface.Tr.FragmentAnnotated

/-! # Experimental F0019 / #248, one scoped walk for annotated and inferred bindings -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)
open Series (Info FitsSize cons)
open DualTail (Kind Context push checkTy target empty)
open CompareGuards (view)
open Scope (Seen)
open Sorted (Value guardInfo push_access)

variable {s : Schema} {h : Header} {k : Kind} {ρ : Context} {ss : List SStmt}
  {e : SExpr} {a : Info} {st : St} {p outer : Span} {Γ : TyEnv} {cx : Cx} {d id : Nat}
  {sc : List (String × Check.Ty × Check.Opaque)}

/-- Extend the prefix only. A Value proves both inferred and expected checking
for the same marks. Push the matching sort only after the initializer. -/
inductive Line (k : Kind) : Context → List SStmt → SExpr → Info → Prop where
  | done {ρ e a : _} (last : Value k ρ e a) : Line k ρ [] e a
  | step (b : Sequential.Binding) {ρ j ss e u v ann : _} (ok : agrees j ann)
      (init : Value j ρ b.value u) (tail : Line k (push ρ b.binder.text j) ss e v) :
      Line k ρ (stmt b ann :: ss) e (cons u v)

inductive Guard : SExpr → Info → Prop where
  | block {stmt ss e a : _} (body sp : Span) (tree : Line .flag empty (stmt :: ss) e a) :
      Guard (.mk (.block (.mk (stmt :: ss) e body)) sp) (guardInfo sp a)

/-- Annotation resolution needs the checker scope both during recording
and in the final translator context. Ordinary expressions ignore these facts. -/
structure ScopedValue (k : Kind) (ρ : Context) (e : SExpr) (a : Info) : Prop where
  size : FitsSize e a
  range : ∀ {p}, Syntax.Located p e → Fits e.sp a.marks
  run : ∀ {p s h st id d want}, Syntax.Located p e → PlainScope st →
    Lookup.Slots (Fusion.access h ρ) s (view h) id st a.marks → 6 * a.height ≤ d →
    (want = none ∨ want = some (checkTy k)) → ∃ lit negLit,
      (exprAt (d+3) e want).run st = .ok ({ty := checkTy k,lit,negLit},
        write id (headerKey (view h)) st a.marks.types a.marks.names)
  translate : ∀ {s h id Γ cx outer}, DualTail.Env h ρ Γ cx → PlainScope cx.st →
    cx.unit = 0 → NamedLt.Plain cx.st →
    Scalar s id cx.st → Syntax.Located outer e → (∀ p, Syntax.Inside outer p → bvAt cx p = none) →
    Seen id cx a.marks → ∀ fuel, 3 * a.height ≤ fuel →
    ∃ t : Tm .empty Γ (target k), tr fuel .empty Γ cx e = .ok ⟨target k,t⟩

theorem ScopedValue.ofValue (ok : Value k ρ e a) : ScopedValue k ρ e a where
  size := ok.size
  range := ok.range
  run loc _ := ok.run loc
  translate env _ _ := ok.translate env

/-- One binding induction for the outer guard, a nested initializer and
a nested tail. All three consume the incoming scope before extending it. -/
inductive Chain (k : Kind) : Context → List SStmt → SExpr → Info → Prop where
  | done {ρ e a : _} (last : ScopedValue k ρ e a) : Chain k ρ [] e a
  | step (b : Sequential.Binding) {ρ j ss e u v ann : _} (ok : agrees j ann)
      (init : ScopedValue j ρ b.value u) (tail : Chain k (push ρ b.binder.text j) ss e v) :
      Chain k ρ (stmt b ann :: ss) e (cons u v)

theorem Line.lift (ok : Line k ρ ss e a) : Chain k ρ ss e a := by
  induction ok with
  | done last => exact .done (.ofValue last)
  | step b agree init _ ih => exact .step b agree (.ofValue init) ih

theorem Chain.range (ok : Chain k ρ ss e a)
    {level} (loc : Syntax.SuffixAt level p ss e) : Fits p a.marks := by
  induction ok generalizing p with
  | done t => exact widen (t.range loc.nil) (within loc.nil)
  | step b _ init _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := location (b := b) loc
    exact (init.range l).concat (ih r) (within l) sub sep

theorem Chain.visit (ok : Chain k ρ ss e a) {level want}
    (loc : Syntax.SuffixAt level p ss e)
    (reads : Lookup.Present (Fusion.access h ρ) id (inScope sc st) a.marks)
    (scope : PlainScope st) (ready : Ready s (view h) id st a.marks.types) (fuel : 6 * a.height ≤ d)
    (ctx : want = none ∨ want = some (checkTy k)) :
    ∃ out, (visitAt (d+3) want ss e).run (inScope sc st) =
      .ok ({ty := checkTy k},inScope out (write id (headerKey (view h)) st a.marks.types a.marks.names)) := by
  have inner {t : St} (plain : PlainScope t) (sc) : PlainScope (inScope sc t) :=
    ⟨plain.cur,plain.root,plain.subs,plain.structs,plain.types⟩
  induction ok generalizing st sc p with
  | done t =>
    obtain ⟨_,_,run⟩ := t.run loc.nil (inner scope sc) ⟨under ready _,reads⟩ fuel ctx
    rw [write_under] at run
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ρ j ss e u v ann matchAnn init _ ih =>
    obtain ⟨l,_,_,_,r⟩ := location (b := b) loc
    have slots : Lookup.Slots (Fusion.access h ρ) s (view h) id (inScope sc st) (u.marks.thenWrite v.marks) :=
      ⟨under ready _,reads⟩
    obtain ⟨before,after⟩ := slots.seq
    simp only [cons] at fuel
    have arg : (ann.map fun _ => checkTy j) = none ∨
        (ann.map fun _ => checkTy j) = some (checkTy j) := by cases ann <;> simp
    obtain ⟨_,_,run⟩ := init.run l (inner scope sc) before (d := d) (by omega) arg
    rw [write_under] at run after
    have fresh : Ready s (view h) id st (v.marks.types ++ u.marks.types) := ready
    have next := (fresh.locals u.marks.names).append.2
    obtain ⟨out,tail⟩ := ih r (sc := (b.binder.text,checkTy j,.none) :: sc)
      (fun a m => push_access (after.2 a m)) (scope_write scope _ _ _ _) next (by omega)
    refine ⟨out,?_⟩
    simp only [cons,Writes.thenWrite,write_append]
    exact visit_cons b scope matchAnn run tail

theorem Chain.translate (ok : Chain k ρ ss e a) (env : DualTail.Env h ρ Γ cx)
    (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    {level} (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx a.marks)
    (fuel : Nat) (depth : 3 * a.height + 1 ≤ fuel) :
    ∃ t : Tm .empty Γ (target k), trBlock fuel .empty Γ cx ss e = .ok ⟨target k,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | done tail =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,run⟩ := tail.translate env scope unit plain scalar (raiseLoc sub loc.nil) safe saved d (by omega)
    refine ⟨t,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b matchAnn init _ ih =>
    simp only [cons] at depth
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,inside,_,r⟩ := location (b := b) loc
    obtain ⟨i,run⟩ := init.translate env scope unit plain scalar (raiseLoc sub l) safe saved.seq.1 d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text _) scope unit plain scalar (sub.trans inside) r safe
      saved.seq.2 (d+1) (by omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [stmt,let_value scope unit matchAnn,run,Bind.bind,Except.bind,tail]
    rfl

theorem Chain.size (ok : Chain k ρ ss e a)
    {m depth env want t sizes} (run : scanAt depth s m env false want sizes ss e = some t) :
    a.height + (sizes.map (·.nodes)).sum ≤ t.size.nodes := by
  induction ok generalizing env sizes with
  | done tail =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,val,rfl⟩ := run
    have bound := tail.size val
    simp [node]; omega
  | @step b _ _ _ _ _ _ ann _ op _ ih =>
    obtain ⟨_,_,val,rest⟩ := scan_step b run
    have left := op.size val
    have right := ih rest
    simp only [cons]
    cases ann <;> simp [node,leaf] at right <;> omega

theorem Line.range (ok : Line k ρ ss e a)
    {level} (loc : Syntax.SuffixAt level p ss e) : Fits p a.marks :=
  ok.lift.range loc

theorem Line.visit (ok : Line k ρ ss e a) {level want}
    (loc : Syntax.SuffixAt level p ss e)
    (reads : Lookup.Present (Fusion.access h ρ) id (inScope sc st) a.marks)
    (scope : PlainScope st) (ready : Ready s (view h) id st a.marks.types) (fuel : 6 * a.height ≤ d)
    (ctx : want = none ∨ want = some (checkTy k)) :
    ∃ out, (visitAt (d+3) want ss e).run (inScope sc st) =
      .ok ({ty := checkTy k},inScope out (write id (headerKey (view h)) st a.marks.types a.marks.names)) :=
  ok.lift.visit loc reads scope ready fuel ctx

theorem Line.translate (ok : Line k ρ ss e a) (env : DualTail.Env h ρ Γ cx)
    (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    {level} (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx a.marks)
    (fuel : Nat) (depth : 3 * a.height + 1 ≤ fuel) :
    ∃ t : Tm .empty Γ (target k), trBlock fuel .empty Γ cx ss e = .ok ⟨target k,t⟩ :=
  ok.lift.translate env scope unit plain scalar sub loc safe saved fuel depth

theorem Line.size (ok : Line k ρ ss e a)
    {m depth env want t sizes} (run : scanAt depth s m env false want sizes ss e = some t) :
    a.height + (sizes.map (·.nodes)).sum ≤ t.size.nodes :=
  ok.lift.size run

inductive ScopedGuard : SExpr → Info → Prop where
  | block {stmt ss e a : _} (body sp : Span) (tree : Chain .flag empty (stmt :: ss) e a) :
      ScopedGuard (.mk (.block (.mk (stmt :: ss) e body)) sp) (guardInfo sp a)

theorem Guard.lift (ok : Guard e a) : ScopedGuard e a := by
  cases ok with
  | block b sp tree => exact .block b sp tree.lift

theorem ScopedGuard.size (ok : ScopedGuard e a) : FitsSize e a := by
  cases ok with | block _ _ tree =>
  intro s m depth env want t run
  obtain ⟨_,_,_,scan,_,size⟩ := Nested.inner_input_at run
  have bound := tree.size scan
  simp [guardInfo,size] at bound ⊢
  omega

theorem ScopedGuard.range (ok : ScopedGuard e a) (loc : Syntax.Located p e) : Fits e.sp a.marks := by
  cases ok with | block _ _ tree =>
  obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
  have fit := tree.range inside
  exact ⟨Mixed.enclose fit.1 sub (.inr lt),(widen fit sub).2⟩

theorem ScopedGuard.consume {q c ty outer} (ok : ScopedGuard c a) (small : a.height ≤ 256)
    (scope : PlainScope st) (loc : Syntax.Located p c)
    (ready : Ready s h id st a.marks.types) (has : h.2.selfParam.isSome = true) :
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
    fun _ bad => by contradiction⟩)
    ⟨scope.cur,scope.root,scope.subs,scope.structs,scope.types⟩ fresh (by omega) (.inr rfl)

theorem ScopedGuard.render (ok : ScopedGuard e a) (scope : PlainScope st) (loc : Syntax.Located p e)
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
  obtain ⟨t,run⟩ := tree.translate env (state.symm ▸ scope) (Witness.Action.context_frame true h st).2
    no concrete (loc.span.trans sub) inside safe seen.tail k (by omega)
  refine ⟨t,?_⟩
  rw [tr,no.want]
  exact run

theorem Guard.size (ok : Guard e a) : FitsSize e a :=
  ok.lift.size

theorem Guard.range (ok : Guard e a) (loc : Syntax.Located p e) : Fits e.sp a.marks :=
  ok.lift.range loc

theorem Guard.consume {q c ty outer} (ok : Guard c a) (small : a.height ≤ 256)
    (scope : PlainScope st) (loc : Syntax.Located p c)
    (ready : Ready s h id st a.marks.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run
        (write id (headerKey h) st a.marks.types a.marks.names) :=
  ok.lift.consume small scope loc ready has

theorem Guard.render (ok : Guard e a) (scope : PlainScope st) (loc : Syntax.Located p e)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain st) (scalar : Scalar s id st)
    (safe : ∀ q, Syntax.Inside p q → bvAt (NamedLt.bound h st) q = none)
    (seen : Seen id (NamedLt.bound h st) a.marks) {d : Nat} (room : 3 * a.height ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h st) e = .ok ⟨.bool,t⟩ :=
  ok.lift.render scope loc has plain scalar safe seen room

end Pipeline.Surface.Tr.Fragment.Annotated
