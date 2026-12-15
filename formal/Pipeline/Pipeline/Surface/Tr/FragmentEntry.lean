import Pipeline.Surface.Tr.FragmentManyTr

/-! # Experimental F0019 / #248, sequential integer predicates from empty locals -/

namespace Pipeline.Surface.Tr.Fragment.Many
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential CoveredBody
open Scope (Anchor)
open Inner (syntaxRules)

/-- Source shapes without recorded tables, chain choices or costs. In a
statement list only the continuation sees the new binder. A bare path
in an otherwise unconstrained position still needs an integer anchor. -/
inductive Value : Option (List SStmt) → List String → SExpr → Prop where
  | use (r : LocalRef) {ns} : Value none ns r.name
  | lit (v : Int) (sp : Span) {ns} : Value none ns (.mk (.int v) sp)
  | negative (v : Int) (p sp : Span) {ns} : Value none ns (.mk (.unary .neg (.mk (.int v) p)) sp)
  | field (ref : FieldCopy.Base) (base f sp) {ns} :
      Value none ns (.mk (.field (.mk ref.kind base) f) sp)
  | arith {ns l r} {op : _root_.Surface.BinaryOp} (sp : Span) (kind : op = .add ∨ op = .sub)
      (left : Value none ns l) (right : Value none ns r) :
      Value none ns (.mk (.binary op l r) sp)
  | block {ns stmt ss e} (body sp : Span) (steps : Value (some (stmt :: ss)) ns e) :
      Value none ns (.mk (.block (.mk (stmt :: ss) e body)) sp)
  | last {ns e} (anchor : Anchor ns e) (tail : Value none ns e) : Value (some []) ns e
  | step (b : Sequential.Binding) {ns ss e} (anchor : Anchor ns b.value)
      (init : Value none ns b.value) (rest : Value (some ss) (b.binder.text :: ns) e) :
      Value (some (b.stmt :: ss)) ns e

inductive Body : List String → List SStmt → SExpr → Prop where
  | compare {ns l r} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq ∧ (Anchor ns l ∨ Anchor ns r))
      (left : Value none ns l) (right : Value none ns r) :
      Body ns [] (.mk (.binary op l r) sp)
  | copyLt (b : Sequential.Binding) (src lhs : LocalRef) {ns r} (sp : Span)
      (copy : b.value = src.name) (used : lhs.use.text = b.binder.text)
      (right : Value none (b.binder.text :: ns) r) :
      Body ns [b.stmt] (.mk (.binary .lt lhs.name r) sp)
  | step (b : Sequential.Binding) {ns ss e} (anchor : Anchor ns b.value)
      (init : Value none ns b.value) (rest : Body (b.binder.text :: ns) ss e) :
      Body ns (b.stmt :: ss) e

variable {ns : List String} {k : Option (List SStmt)} {ss : List SStmt} {e : SExpr}
  {s : Schema} {h : Header} {hs : List Header} {id d n : Nat} {st last : St}
  {w : Writes} {p outer : Span}

theorem Value.traces (syntaxOnly : Value k ns e) :
    Cases k (∃ w flat n, Layer syntaxRules none ns e w flat n)
      (fun ss => ∃ w n, Layer syntaxRules (some ss) ns e w ⟨[],[]⟩ n) := by
  induction syntaxOnly with
  | use r => exact ⟨_,_,_,.base (.base (.use r trivial))⟩
  | lit v sp => exact ⟨_,_,_,.base (.base (.lit v sp))⟩
  | negative v p sp => exact ⟨_,_,_,.base (.base (.negative v p sp))⟩
  | field r base f sp => exact ⟨_,_,_,.base (.base (.field r base f sp trivial))⟩
  | @arith ns l r op sp kind _ _ il ir =>
    obtain ⟨_,_,_,a⟩ := il
    obtain ⟨_,_,_,b⟩ := ir
    cases chain : leftChain op l with
    | false => exact ⟨_,_,_,.pair sp kind chain a b⟩
    | true => exact ⟨_,_,_,.more sp kind chain a b⟩
  | block body sp _ ih =>
    obtain ⟨_,_,steps⟩ := ih
    exact ⟨_,_,_,.block body sp steps⟩
  | last anchor _ ih =>
    obtain ⟨_,_,_,tail⟩ := ih
    exact ⟨_,_,.last anchor tail⟩
  | step b anchor _ _ il ir =>
    obtain ⟨_,_,_,init⟩ := il
    obtain ⟨_,_,rest⟩ := ir
    exact ⟨_,_,.step b anchor init rest⟩

/-- A bare integer path must name a previous local, even before the
individual sorts of those locals have been reconstructed. -/
theorem integer_path (r : LocalRef) {env : Env}
    (hit : resolveValue s (env ++ Sequential.locals h []) ⟨[r.use],r.path⟩ none = some .int) :
    r.use.text ∈ env.map Prod.fst := by
  induction env with
  | nil => exact (path_iff r (ns := []) hit).mp rfl
  | cons a env ih =>
    obtain ⟨x,_⟩ := a
    by_cases eq : r.use.text = x
    · exact List.mem_cons.mpr (.inl eq)
    · refine List.mem_cons.mpr (.inr (ih ?_))
      simpa only [List.cons_append,resolveValue,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using hit

/-- In `let y = x; y < rhs` the comparison forces the type of the
copy. No anchor on x is required, including when y shadows x. -/
theorem copy_lt (b : Sequential.Binding) (src lhs : LocalRef) {env : Env}
    {sp r m action want sizes t} (copy : b.value = src.name) (used : lhs.use.text = b.binder.text)
    (run : scanAt 16 s m (env ++ Sequential.locals h []) action want sizes
      [b.stmt] (.mk (.binary .lt lhs.name r) sp) = some t) :
    Anchor (env.map Prod.fst) b.value := by
  obtain ⟨j,init,last⟩ := scanAt_step b run
  simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at last
  obtain ⟨_,tail,_⟩ := last
  obtain ⟨a,_,_,_,left,_,ok⟩ := LocalTail.split tail
  unfold LocalRef.name at left
  rw [expr] at left
  simp only [resolveValue,List.lookup_cons,used,beq_self_eq_true,pure,Option.bind_eq_bind,
    Option.bind_some,Option.some.injEq] at left
  subst a
  obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
  have num : j.ty = .int := by
    cases eq : j.ty <;> simp only [eq] at ret <;> first | rfl | contradiction
  rw [copy,LocalRef.name,expr] at init
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at init
  obtain ⟨ty,hit,rfl⟩ := init
  change ty = .int at num
  rw [copy]
  exact integer_path src (num ▸ hit)

theorem Body.scan (body : Body ns ss e) {env : Env} {m action want sizes t}
    (names : ns = env.map Prod.fst)
    (run : scanAt 16 s m (env ++ Sequential.locals h []) action want sizes ss e = some t) :
    ∃ w, Tree ns ss e w := by
  induction body generalizing env sizes with
  | compare sp cmp left right =>
    obtain ⟨_,_,_,a⟩ := left.traces
    obtain ⟨_,_,_,b⟩ := right.traces
    exact ⟨_,.done (.compare sp cmp a b)⟩
  | copyLt b src lhs sp copy used right =>
    obtain ⟨_,_,_,rhs⟩ := right.traces
    have anchor := copy_lt b src lhs copy used run
    rw [← names] at anchor
    have init := Value.traces (ns := env.map Prod.fst) (.use src)
    rw [← names,← copy] at init
    obtain ⟨_,_,_,value⟩ := init
    exact ⟨_,.step b anchor value
      (.done (.compare sp (.inl rfl) (.base (.base (.use lhs trivial))) rhs))⟩
  | step b anchor init _ ih =>
    obtain ⟨_,_,_,a⟩ := init.traces
    obtain ⟨i,_,tail⟩ := scanAt_step b run
    obtain ⟨_,rest⟩ := ih (env := (b.binder.text,i.ty) :: env) (by rw [names]; rfl) tail
    exact ⟨_,.step b anchor a rest⟩

theorem Body.traces (body : Body [] ss e) (shape : h.2.body = .mk ss e outer)
    (input : BodyInput s h) : ∃ w, Tree [] ss e w := by
  obtain ⟨t,run,_⟩ := input
  rw [shape] at run
  exact body.scan (h := h) (env := []) (s := s) (m := h.1.isSome)
    (action := h.2.kind == .action) (want := some (resultSort h.2)) (sizes := []) (t := t) rfl run

theorem Tree.bounds (tree : Tree [] ss e w) (shape : h.2.body = .mk ss e outer)
    (placed : Syntax.Placed h.2) : Fits h.2.span w := by
  obtain ⟨_,sub,loc⟩ := placed.suffix shape
  exact widen (tree.ranges loc) sub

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

theorem Tree.advance (tree : Tree [] ss e w) (shape : h.2.body = .mk ss e outer)
    (budget : Budget s h) (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st)
    (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finishParams w.types w.names id h st) ∧
      LoopReady s id hs (finishParams w.types w.names id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨kind,provide⟩ := tree.entry shape input placed sig
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨_,ok,lim⟩ := provide label fields
  obtain ⟨bounds,paths⟩ := tree.bounds shape placed
  obtain ⟨_,_,loc⟩ := placed.suffix shape
  let t := enterBody id h st
  have fresh : Ready s h id t w.types :=
    ⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      bounds.unique,fun a m => ready.fresh (.head _) (bounds.inside a m)⟩
  have checked := ok.block loc fresh (outer := outer) (d := 99996) (by have := lim budget; omega)
  refine ⟨?_,written_suffix ready bounds.inside paths.1⟩
  have run : (checkBody id h.2).run t =
      .ok ((),write id (headerKey h) t w.types w.names) := by
    simp only [checkBody,kind,Check.block,shape,StateT.run_bind]
    rw [show checkDepth = 99996 + 3 + 1 from rfl,checked]
    rfl
  rw [bodyLoop_cons ready.scope sig hit,run]
  rfl

theorem Tree.predicate (tree : Tree [] ss e w) (shape : h.2.body = .mk ss e outer)
    (budget : Budget s h) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams w.types w.names id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨_,ok,lim⟩ := (tree.entry shape input placed sig).2 label fields
  obtain ⟨bounds,paths⟩ := tree.bounds shape placed
  obtain ⟨_,sub,loc⟩ := placed.suffix shape
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  obtain ⟨t,run⟩ := ok.translate (Scope.origin h last)
    (show NamedLt.Plain (NamedLt.bound h last).st by rw [state]; exact plain)
    (show Scalar s id (NamedLt.bound h last).st by rw [state]; exact scalar)
    sub loc (fun _ => written_no_bv bounds ready body plain scalar)
    ⟨(written_types bounds ready body).1,(written_names paths ready body).1⟩ 999
    (by have := lim budget; omega)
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

end Pipeline.Surface.Tr.Fragment.Many
