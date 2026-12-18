import Pipeline.Surface.Tr.FragmentProjection

/-! # Experimental F0019 / #248, a match over a captured state field

An action match checks its scrutinee without a hint. The pattern uses
the resulting variant for lookup. Each branch enters a fresh scope
above the projection binding, then exits before the next branch.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem variants {st : St} {id name cs}
    (layout : st.types[id]? = some (TypeDef.mk name (.variant cs))) :
    (variantCtors (.def_ id)).run st = .ok (some cs, st) := by
  obtain ⟨lt, atId⟩ := Array.getElem?_eq_some_iff.mp layout
  simp only [variantCtors, defOf, StateT.run_bind, StateT.run_get,
    StateT.run_pure, pure_bind, getElem!_pos st.types id lt, atId]
  rfl

/-- Contextual resolution returns the declared index without introducing
a pattern variable or changing the resolution table. -/
theorem tag_pattern (d : Nat) {st : St} {id i name cs} (x : Ident) (p sp : Span)
    (layout : st.types[id]? = some (TypeDef.mk name (.variant cs)))
    (found : cs.findIdx? (·.name == x.text) = some i)
    (tag : cs[i]? = some (Check.Ctor.mk x.text [])) :
    (patternAt (d + 2) (.mk (.path ⟨[x], p⟩) sp) (.def_ id) none).run st =
      .ok (.ctor i [], { st with patternRoles := st.observePattern sp (.def_ id) (.ctor (.def_ id) i) }) := by
  have hit : (resolveCtorAt (d + 1) ⟨[x], p⟩ (some (.def_ id))).run st =
      .ok (some (.def_ id, i), st) := by
    rw [resolveCtorAt]
    simp only [scopedPath, scopedPath.go, StateT.run_bind, StateT.run_get, StateT.run_pure,
      pure_bind, variants layout, ok_bind, found]
    rfl
  have caught {α : Type} (a : Check.M α) (k : Check.Diag → Check.M α) :
      (tryCatch a k).run st = tryCatch (a.run st) (fun err => (k err).run st) := rfl
  have caughtOk {α : Type} (v : α) (k : Check.Diag → Except Check.Diag α) :
      tryCatch (Except.ok v) k = .ok v := rfl
  obtain ⟨bound, atI⟩ := List.getElem?_eq_some_iff.mp tag
  rw [patternAt]
  simp only [StateT.run_bind, variants layout, ok_bind, Option.isSome_some, ↓reduceIte,
    caught, hit, caughtOk, Option.getD_some, tag, Option.isNone_some, bne_self_eq_false,
    Bool.false_or, Bool.false_eq_true, getElem!_pos cs i bound, atI, List.isEmpty_nil]
  rfl

private theorem variant_not_struct {st : St} {id name cs}
    (layout : st.types[id]? = some (TypeDef.mk name (.variant cs))) :
    (Check.structFields (.def_ id)).run st = .ok (none, st) := by
  obtain ⟨lt, atId⟩ := Array.getElem?_eq_some_iff.mp layout
  simp only [Check.structFields, defOf, StateT.run_bind, StateT.run_get,
    StateT.run_pure, pure_bind, getElem!_pos st.types id lt, atId]
  rfl

theorem tag_default_exhaustive {st : St} {id name a b} (sp : Span)
    (layout : st.types[id]? = some (TypeDef.mk name (.variant [⟨a, []⟩, ⟨b, []⟩]))) :
    (exhaustive (.def_ id) [.ctor 0 [], .wild] sp).run st = .ok ((), st) := by
  have hs : (heads (.def_ id)).run st =
      .ok (some [⟨.ctor 0, a, []⟩, ⟨.ctor 1, b, []⟩], st) := by
    simp only [heads, StateT.run_bind, variant_not_struct layout, variants layout, ok_bind]
    rfl
  unfold exhaustive missing uncovered
  rw [show checkDepth = 99999 + 1 from rfl, uncoveredAt]
  have base (rows : List (List IPat)) :
      uncoveredAt 99999 [] rows = pure (if rows.isEmpty then some [] else none) := by
    rw [show 99999 = 99998 + 1 from rfl, uncoveredAt]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.head!,
    IPat.flatten, List.cons_append, List.nil_append, List.append_nil, List.tail_cons]
  split
  · rename_i impossible; exact absurd impossible (by decide)
  simp only [StateT.run_bind, hs, ok_bind, List.forIn_cons, List.map_nil, base]
  rfl


namespace Capture
open Witness

def header (x : String) : Header := (some (ident "S" 42), Witness.step x)

def copy (x : String) : FieldCopy :=
  let use := ident x 182
  ⟨⟨132,136⟩, ident "n" 137, ⟨132,138⟩, (ident x 126).span, (ident x 126).span,
    ⟨126,129⟩, ⟨122,139⟩, ident "S" 175, ⟨175,176⟩, ⟨179,180⟩, use, use.span,
    use.span, ⟨175,187⟩⟩

def fallback : IntRecord :=
  ⟨ident "S" 206, ⟨206,207⟩, ident "n" 210, 0, ⟨213,214⟩, ⟨206,216⟩⟩

def choice (x : String) : _root_.Surface.Expr :=
  .mk (.match_ (ref "A" 154) [
    .mk (.mk (.path (path "A" 170)) ⟨170,171⟩) (copy x).term ⟨170,187⟩,
    .mk (.mk .wild ⟨201,202⟩) fallback.term ⟨201,216⟩]) ⟨148,227⟩

def tags : Check.DefKind := .variant [⟨"A", []⟩, ⟨"B", []⟩]

def state : Check.DefKind := .struct [⟨"n", .int⟩]

/-- Exact updates for this ordinary action. The checker writes the
base before the projection, then installs the local in the new scope. -/
def bound (x : String) (id : Nat) (st : St) : St :=
  let ctx := bodyContext id (header x)
  let file := st.units[st.cur]!.path
  {st with
    typed := (st.typed.push (file, ⟨132,136⟩, .def_ id)).push (file, ⟨132,138⟩, .int)
    tyAt := (st.tyAt.insert (st.cur,132,136) (.def_ id)).insert (st.cur,132,138) .int
    synthetic := false, within := some "S::step", selfTy? := some (.def_ id)
    body := {ctx with scopes := [(x, .int, st.plainFields.getD (id, "n") .none)] :: ctx.scopes}}

-- The scrutinee is visited immediately before the first tag pattern.
def tagged (eid : Nat) (st : St) (tested := true) : St :=
  {st with
    patternRoles := if tested then st.observePattern ⟨170,171⟩ (.def_ eid) (.ctor (.def_ eid) 0)
      else st.patternRoles
    resAt := st.resAt.insert (0,154,155) (.ctor (.def_ eid) 0)
    resClash := st.afterRes none 0 154 155 (.ctor (.def_ eid) 0)
    typed := st.typed.push (st.units[st.cur]!.path, ⟨154,155⟩, .def_ eid)
    tyAt := st.tyAt.insert (st.cur,154,155) (.def_ eid)}

def matched (eid : Nat) (st : St) : St :=
  { st with patternRoles := st.observePattern ⟨170,171⟩ (.def_ eid) (.ctor (.def_ eid) 0) }

def used (x : String) (id : Nat) (st : St) : St :=
  let p := (ident x 182).span
  let file := st.units[st.cur]!.path
  {st with
    resAt := st.resAt.insert (st.cur,p.lo,p.hi) (.local_ x)
    resClash := st.afterRes none st.cur p.lo p.hi (.local_ x)
    typed := (st.typed.push (file, p, .int)).push (file, ⟨175,187⟩, .def_ id)
    tyAt := (st.tyAt.insert (st.cur,p.lo,p.hi) .int).insert (st.cur,175,187) (.def_ id)}

def defaulted (id : Nat) (st : St) : St :=
  let file := st.units[st.cur]!.path
  {st with
    typed := (st.typed.push (file, ⟨213,214⟩, .int)).push (file, ⟨206,216⟩, .def_ id)
    tyAt := (st.tyAt.insert (st.cur,213,214) .int).insert (st.cur,206,216) (.def_ id)}

def written (x : String) (id eid : Nat) (st : St) : St :=
  defaulted id (used x id (tagged eid (bound x id st)))

def finish (x : String) (id eid : Nat) (st : St) : St :=
  {leaveBody st (written x id eid st) with cur := 0}

private def push (st : St) : St :=
  {st with body := {st.body with scopes := [] :: st.body.scopes}}

private theorem first_arm (d : Nat) (x : String) {st : St} {id : Nat}
    (ordinary : st.synthetic = false) (plain : PlainScope st)
    (hit : st.names.get? "S" = some (.def_ id))
    (slot : st.types[id]? = some ⟨"S", state⟩)
    {shape : Opaque} (found : (st.body.scopes.findSome? fun sc => sc.lookup x) = some (.int, shape))
    (child : FreshType st "S::step" (ident x 182).span)
    (root : FreshType st "S::step" ⟨175,187⟩) :
    (stepBranchAt (d + 10) (copy x).term (.def_ id)).run (push st) =
      .ok ((), push (used x id st)) := by
  let r : IntRecord := ⟨ident "S" 175, ⟨175,176⟩, ident "n" 179, 0,
    (ident x 182).span, ⟨175,187⟩⟩
  have run := r.local_expr_ok (shape := shape) d (ident x 182) (ident x 182).span
    (id := id) (st := push st) (name := "S") (key := "S::step")
    ⟨plain.cur, plain.root, plain.subs, plain.structs, plain.types⟩
    (by exact hit) slot (by exact found)
    ⟨child.record, child.mono, child.within, child.span, child.instanceKey⟩
    ⟨root.record, root.mono, root.within, root.span, root.instanceKey⟩ (by change 175 < 182; decide)
  change (exprAt (d + 8) (copy x).term (some (.def_ id))).run (push st) = _ at run
  rw [stepBranchAt]
  simp only [FieldCopy.term, Expr.k] at run ⊢
  rw [stepAt]
  simp only [Expr.k]
  rw [actionCallAt]
  simp only [Expr.k, StateT.run_bind, StateT.run_pure, pure_bind, run, ok_bind]
  simp only [IntRecord.written, used, push, saveLocal, saveType, ordinary,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem second_arm (d : Nat) {st : St} {id : Nat}
    (ordinary : st.synthetic = false) (plain : PlainScope st)
    (hit : st.names.get? "S" = some (.def_ id))
    (slot : st.types[id]? = some ⟨"S", state⟩)
    (child : FreshType st "S::step" ⟨213,214⟩)
    (root : FreshType st "S::step" ⟨206,216⟩) :
    (stepBranchAt (d + 10) fallback.term (.def_ id)).run (push st) =
      .ok ((), push (defaulted id st)) := by
  have run := fallback.expr_ok (d + 1) (id := id) (st := push st) (name := "S") (key := "S::step")
    ⟨plain.cur, plain.root, plain.subs, plain.structs, plain.types⟩
    (by exact hit) slot
    ⟨child.record, child.mono, child.within, child.span, child.instanceKey⟩
    ⟨root.record, root.mono, root.within, root.span, root.instanceKey⟩ (by decide)
  rw [stepBranchAt]
  simp only [IntRecord.term, Expr.k] at run ⊢
  rw [stepAt]
  simp only [Expr.k]
  rw [actionCallAt]
  simp only [Expr.k, StateT.run_bind, StateT.run_pure, pure_bind, run, ok_bind]
  simp only [IntRecord.written, defaulted, push, saveType, ordinary, Bool.false_eq_true, ↓reduceIte]
  rfl


def pop (st : St) : St :=
  {st with body := {st.body with scopes := st.body.scopes.tail}}

private theorem scoped_arm (d : Nat) (p : _root_.Surface.Pattern) (e : _root_.Surface.Expr)
    {st u t id eid pv}
    (pat : (patternAt d p (.def_ eid) none).run (push st) = .ok (pv, push u))
    (arm : (stepBranchAt d e (.def_ id)).run (push u) = .ok ((), t)) :
    (Check.scope do
      let v ← patternAt d p (.def_ eid) none
      stepBranchAt d e (.def_ id)
      pure v).run st = .ok (pv, pop t) := by
  rw [arm_scope]
  change ((do
    let v ← patternAt d p (.def_ eid) none
    stepBranchAt d e (.def_ id)
    pure v).run (push st)).map _ = _
  simp only [StateT.run_bind, pat, ok_bind, arm]
  rfl

private theorem choice_run (d : Nat) (x : String) {st a b c id eid}
    (scrut : (exprAt (d + 10) (ref "A" 154) none).run st =
      .ok ({ty := .def_ eid}, a))
    (enum : a.types[eid]? = some ⟨"E", tags⟩)
    (first : (stepBranchAt (d + 10) (copy x).term (.def_ id)).run (push (matched eid a)) = .ok ((), push b))
    (second : (stepBranchAt (d + 10) fallback.term (.def_ id)).run (push b) = .ok ((), push c))
    (last : c.types[eid]? = some ⟨"E", tags⟩) :
    (stepAt (d + 11) (choice x) (.def_ id)).run st = .ok ((), c) := by
  have pat := tag_pattern (d + 8) (st := push a) (id := eid) (i := 0) (name := "E")
    (cs := [⟨"A", []⟩, ⟨"B", []⟩]) (ident "A" 170) ⟨170,171⟩ ⟨170,171⟩ enum (by rfl) rfl
  have wild : (patternAt (d + 10) (.mk .wild ⟨201,202⟩) (.def_ eid) none).run (push b) =
      .ok (.wild, push b) := by rw [patternAt]; rfl
  change (patternAt (d + 10) (.mk (.path (path "A" 170)) ⟨170,171⟩) (.def_ eid) none).run
    (push a) = .ok (.ctor 0 [], push (matched eid a)) at pat
  have left := scoped_arm _ _ _ pat first
  have right := scoped_arm _ _ _ wild second
  have exit (u : St) : pop (push u) = u := rfl
  rw [exit] at left right
  unfold choice
  rw [stepAt]
  simp only [Expr.k, List.forIn_cons, List.forIn_nil, StateT.run_bind,
    scrut, ok_bind, left, right, StateT.run_pure, pure_bind, List.nil_append,
    List.cons_append]
  exact tag_default_exhaustive (name := "E") (a := "A") (b := "B") _ last


variable {s : Schema} {id eid : Nat} {st : St} {x : String} {hs : List Header}

private theorem width (ready : LoopReady s id (header x :: hs) st) :
    0 < x.utf8ByteSize ∧ x.utf8ByteSize ≤ 3 := by
  have placed := (ready.inputs _ (.head _)).1
  have spaced := placed.let_path (p := path x 126) (patSp := ⟨126,129⟩)
    (e := field 132) (stmt := ⟨122,139⟩) (tail := choice x) (b := ⟨112,233⟩) rfl
  change 126 ≤ 126 ∧ 126 < 126 + x.utf8ByteSize ∧ 126 + x.utf8ByteSize ≤ 129 at spaced
  omega

private theorem later (ready : LoopReady s id (header x :: hs) st) (eid : Nat)
    {q : Span} (inside : Syntax.Inside ⟨89,233⟩ q) (after : 154 < q.lo) :
    FreshType (tagged eid (bound x id st)) "S::step" q := by
  have fresh := ready.clear (header x) (.head _) q inside
  refine ⟨ready.record, ready.mono, rfl, ?_, ?_⟩
  · have a : 132 ≠ q.lo := by omega
    change (((st.tyAt.insert (st.cur,132,136) (.def_ id)).insert
      (st.cur,132,138) .int).insert (st.cur,154,155) (.def_ eid)).get?
        (st.cur,q.lo,q.hi) = none
    simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, ready.scope.plain.cur,
      a, Nat.ne_of_lt after, false_and, and_false, ↓reduceIte, fresh.ty]
  · change st.monoTy.get? ("S::step",st.cur,q.lo,q.hi) = none
    rw [ready.scope.plain.cur, fresh.monoTy]

private theorem latest (ready : LoopReady s id (header x :: hs) st) (eid : Nat)
    {q : Span} (inside : Syntax.Inside ⟨89,233⟩ q) (after : 182 < q.lo) :
    let t := tagged eid (bound x id st)
    FreshType (used x id t) "S::step" q := by
  let t := tagged eid (bound x id st)
  have fr := later ready eid inside (by omega)
  refine ⟨fr.record, fr.mono, fr.within, ?_, fr.instanceKey⟩
  change ((t.tyAt.insert (t.cur,182,182+x.utf8ByteSize) .int).insert
    (t.cur,175,187) (.def_ id)).get? (t.cur,q.lo,q.hi) = none
  have b : 175 ≠ q.lo := by omega
  simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, b, Nat.ne_of_lt after,
    false_and, and_false, ↓reduceIte]
  exact fr.span

private theorem scrutinee (ready : LoopReady s id (header x :: hs) st)
    (apart : x ≠ "A") (empty : st.consts.contains "A" = false)
    (ctor : st.ctors.get? "A" = some [(eid,0)])
    (enum : st.types[eid]? = some ⟨"E", tags⟩) (d : Nat) :
    (exprAt (d + 10) (ref "A" 154) none).run (bound x id st) =
      .ok ({ty := .def_ eid}, tagged eid (bound x id st) false) := by
  have plain := ready.scope.plain
  refine bare_tag (d + 5) (st := bound x id st) (sp := ⟨154,155⟩)
    (id := eid) (i := 0) (name := "E") (key := "S::step")
    (cs := [⟨"A", []⟩, ⟨"B", []⟩]) (ident "A" 154) ⟨154,155⟩
    ⟨plain.cur, plain.root, plain.subs, plain.structs, plain.types⟩ rfl rfl ?_ empty
    (by decide) ctor enum rfl ⟨ready.record, ready.mono, rfl, ?_, ?_⟩
  · change ([[(x, Check.Ty.int, st.plainFields.getD (id, "n") .none)],
        [("self", .def_ id, .none)]].findSome? fun sc =>
      sc.lookup "A") = none
    simp [Ne.symm apart]
  · have fresh := ready.clear _ (.head _) ⟨154,155⟩ (by
      change Syntax.Inside ⟨89,233⟩ _
      unfold Syntax.Inside; decide)
    change ((st.tyAt.insert (st.cur,132,136) (.def_ id)).insert
      (st.cur,132,138) .int).get? (st.cur,154,155) = none
    simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, plain.cur,
      show (132 : Nat) ≠ 154 by decide, false_and, and_false, ↓reduceIte]
    exact fresh.ty
  · change st.monoTy.get? ("S::step",st.cur,154,155) = none
    rw [plain.cur]
    exact (ready.clear _ (.head _) ⟨154,155⟩ (by
      change Syntax.Inside ⟨89,233⟩ _
      unfold Syntax.Inside; decide)).monoTy _


private theorem match_step (ready : LoopReady s id (header x :: hs) st)
    (apart : x ≠ "A") (empty : st.consts.contains "A" = false)
    (ctor : st.ctors.get? "A" = some [(eid,0)])
    (enum : st.types[eid]? = some ⟨"E", tags⟩)
    (hit : st.names.get? "S" = some (.def_ id))
    (slot : st.types[id]? = some ⟨"S", state⟩) (d : Nat) :
    (stepAt (d + 11) (choice x) (.def_ id)).run (bound x id st) =
      .ok ((), written x id eid st) := by
  have p := ready.scope.plain
  have useSpan : Syntax.Inside ⟨89,233⟩ (ident x 182).span := by
    have h := width ready
    simp only [Syntax.Inside, ident]; omega
  let a := tagged eid (bound x id st)
  let b := used x id a
  have first := first_arm d x (shape := st.plainFields.getD (id, "n") .none) (st := a) (id := id) rfl
    ⟨p.cur, p.root, p.subs, p.structs, p.types⟩ hit slot (by
      change ([[(x, Check.Ty.int, st.plainFields.getD (id, "n") .none)],
        [("self", .def_ id, .none)]].findSome? fun sc => sc.lookup x) = _
      simp)
    (later ready eid useSpan (by change 154 < 182; decide))
    (later ready eid (by unfold Syntax.Inside; decide) (by decide))
  have second := second_arm d (st := b) (id := id) rfl
    ⟨p.cur, p.root, p.subs, p.structs, p.types⟩ hit slot
    (latest ready eid (by unfold Syntax.Inside; decide) (by decide))
    (latest ready eid (by unfold Syntax.Inside; decide) (by decide))
  have next : matched eid (tagged eid (bound x id st) false) = a := rfl
  refine choice_run d x (scrutinee ready apart empty ctor enum d) enum ?_ second enum
  rw [next]
  exact first

/-- The match is a step, so the trace ends at the default record.
Neither the match nor the patterns have separate expression entries. -/
theorem step_block (ready : LoopReady s id (header x :: hs) st)
    (apart : x ≠ "A") (empty : st.consts.contains "A" = false)
    (ctor : st.ctors.get? "A" = some [(eid,0)])
    (enum : st.types[eid]? = some ⟨"E", tags⟩)
    (hit : st.names.get? "S" = some (.def_ id))
    (slot : st.types[id]? = some ⟨"S", state⟩) (d : Nat) :
    (stepBlockAt (d + 12) (Witness.step x).body (.def_ id)).run (enterBody id (header x) st) =
      .ok ((), pop (written x id eid st)) := by
  let h := header x
  have leaf : StateLeaf (enterBody id h st) id "S::step" .selfValue (enterBody id h st) :=
    .self rfl rfl
  have run := (copy x).let_step (d + 3) ⟨112,233⟩ (choice x) (name := "S") (ty := .int)
    leaf slot
    (ready.fresh (.head _) (p := ⟨132,136⟩) (by
      change Syntax.Inside ⟨89,233⟩ _; unfold Syntax.Inside; decide))
    (ready.fresh (.head _) (p := ⟨132,138⟩) (by
      change Syntax.Inside ⟨89,233⟩ _; unfold Syntax.Inside; decide))
    (by change 136 < 138; decide)
  have eq : (stepBlockAt (d + 12) (Witness.step x).body (.def_ id)).run (enterBody id h st) =
      ((stepAt (d + 11) (choice x) (.def_ id)).run (bound x id st)).map
        (fun u => ((), pop u.2)) := by
    have law : lawCopy h.1 h.2 = false := by
      change lawCopy (some (ident "S" 42)) (Witness.step "") = false
      decide
    simp only [FieldCopy.projected, saveType, enterBody, law, Bool.false_eq_true, ↓reduceIte] at run
    exact run
  rw [eq, match_step ready apart empty ctor enum hit slot]
  rfl


def Recorded (x : String) (id eid : Nat) (t : St) : Prop :=
  let hi := 182 + x.utf8ByteSize
  t.tyAt.get? (0,132,136) = some (.def_ id) ∧
  t.tyAt.get? (0,132,138) = some .int ∧
  t.tyAt.get? (0,154,155) = some (.def_ eid) ∧
  t.resAt.get? (0,154,155) = some (.ctor (.def_ eid) 0) ∧
  t.resAt.get? (0,182,hi) = some (.local_ x) ∧
  t.tyAt.get? (0,182,hi) = some .int ∧
  t.tyAt.get? (0,175,187) = some (.def_ id) ∧
  t.tyAt.get? (0,213,214) = some .int ∧
  t.tyAt.get? (0,206,216) = some (.def_ id) ∧
  t.resAt.get? (0,170,171) = none ∧
  t.resAt.get? (0,201,202) = none ∧
  t.tyAt.get? (0,148,227) = none

theorem recorded (ready : LoopReady s id (header x :: hs) st) (eid : Nat) :
    Recorded x id eid (finish x id eid st) := by
  have fresh {a b : Nat} (h : Syntax.Inside ⟨89,233⟩ ⟨a,b⟩) :=
    ready.clear _ (.head _) ⟨a,b⟩ h
  have pat : st.resAt.get? (0,170,171) = none :=
    (fresh (a := 170) (b := 171) (by unfold Syntax.Inside; decide)).res
  have wild : st.resAt.get? (0,201,202) = none :=
    (fresh (a := 201) (b := 202) (by unfold Syntax.Inside; decide)).res
  have expr : st.tyAt.get? (0,148,227) = none :=
    (fresh (a := 148) (b := 227) (by unfold Syntax.Inside; decide)).ty
  simp only [Recorded, finish, leaveBody, written, defaulted, used, tagged, bound, ident,
    ready.scope.plain.cur, Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, pat, wild, expr]
  simp

theorem suffix (ready : LoopReady s id (header x :: hs) st) (eid : Nat) :
    LoopReady s id hs (finish x id eid st) := by
  have o := ready.scope
  have order := List.pairwise_cons.mp ready.ordered
  dsimp only [finish, leaveBody, written, defaulted, used, tagged, bound]
  refine ⟨⟨⟨rfl, o.plain.root, o.plain.subs, o.plain.structs, o.plain.types⟩,
    o.other, o.hit, o.layout⟩, ready.pending, ready.record, ready.mono, order.2,
    fun k mem => ready.inputs k (.tail _ mem), ?_⟩
  intro k mem p inside
  have le : 233 ≤ p.lo := Nat.le_trans (order.1 k mem) inside.1
  have fresh := ready.clear k (.tail _ mem) p inside
  refine ⟨?_, ?_, fresh.monoTy, fresh.monoRes⟩ <;>
    simp only [ident, o.plain.cur,
      Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, show 132 ≠ p.lo by omega,
      show 154 ≠ p.lo by omega, show 182 ≠ p.lo by omega, show 175 ≠ p.lo by omega,
      show 213 ≠ p.lo by omega, show 206 ≠ p.lo by omega,
      false_and, and_false, ↓reduceIte, fresh.ty, fresh.res]

theorem advance (ready : LoopReady s id (header x :: hs) st)
    (apart : x ≠ "A") (empty : st.consts.contains "A" = false)
    (ctor : st.ctors.get? "A" = some [(eid,0)])
    (enum : st.types[eid]? = some ⟨"E", tags⟩)
    (hit : st.names.get? "S" = some (.def_ id))
    (slot : st.types[id]? = some ⟨"S", state⟩) (ds : List Check.Diag) :
    let mid := finish x id eid st
    (bodyLoop (header x :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
    Recorded x id eid mid ∧ LoopReady s id hs mid := by
  refine ⟨?_, recorded ready eid, suffix ready eid⟩
  obtain ⟨_, _, sig, found, _⟩ := ready.inputs _ (.head _)
  rw [bodyLoop_cons ready.scope sig found]
  have body : (checkBody id (header x).2).run (enterBody id (header x) st) =
      .ok ((), pop (written x id eid st)) :=
    step_block ready apart empty ctor enum hit slot 99988
  rw [body]
  rfl


def init : IntRecord :=
  ⟨ident "S" 72, ⟨72,73⟩, ident "n" 76, 0, ⟨79,80⟩, ⟨72,82⟩⟩

def start (x : String) : Header :=
  (some (ident "S" 42), (methods x).items[0]'(by change 0 < 4; decide))

def predicates (x : String) : List Header :=
  [(some (ident "S" 42), (methods x).items[2]'(by change 2 < 4; decide)),
   (some (ident "S" 42), (methods x).items[3]'(by change 3 < 4; decide))]

def after (x : String) (id eid : Nat) (st : St) : St :=
  finish x id eid (init.finish id (start x) st)

private def decl : _root_.Surface.TypeItem :=
  ⟨ident "E" 5, [], .variant [⟨ident "A" 11, .none, ⟨11,12⟩⟩,
    ⟨ident "B" 15, .none, ⟨15,16⟩⟩], ⟨0,16⟩⟩

private theorem installed {f : SourceFile} (hf : (graph x).files = [f]) {base t}
    (tables : DefinedTypes f.ast.items base t) :
    ∃ n, t.types[n]? = some ⟨"E", tags⟩ ∧ t.ctors.get? "A" = some [(n,0)] := by
  have eq : f = (graph x).files[0]'(by change 0 < 1; decide) := List.singleton_inj.mp hf.symm
  have mem : _root_.Surface.Item.type decl ∈ f.ast.items := by rw [eq]; exact .head _
  obtain ⟨n, k, hit, slot, layout⟩ := tables.installed _ mem "E" rfl
  obtain ⟨cs, given, kind, _⟩ := layout
  change _root_.Surface.TypeDef.variant _ = _ at given
  cases given
  subst k
  refine ⟨n, slot, ?_⟩
  rw [tables.lookup, eq]
  simp only [graph, withMethods, List.getElem_cons_zero, List.flatMap_cons, itemHits, ident, hit]
  rfl


private theorem actions (ready : LoopReady s id (start x :: header x :: hs) st)
    (apart : x ≠ "A") (empty : st.consts.contains "A" = false)
    (ctor : st.ctors.get? "A" = some [(eid,0)])
    (enum : st.types[eid]? = some ⟨"E", tags⟩)
    (slot : st.types[id]? = some ⟨s.state, state⟩) (ds : List Check.Diag) :
    let mid := after x id eid st
    (bodyLoop (start x :: header x :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
    Recorded x id eid mid ∧ LoopReady s id hs mid := by
  have owner : "S" = s.state := (ready.inputs (start x) (.head _)).2.2.1.1
  obtain ⟨run, tail⟩ := init.advance ready rfl (outer := ⟨70,84⟩) rfl slot ds
  have law : lawCopy (start x).1 (start x).2 = false := by
    change lawCopy (start "").1 (start "").2 = false
    decide
  have hit := ready.scope.hit
  rw [← owner] at slot hit
  rw [run]
  refine advance tail apart (eid := eid) ?_ ?_ ?_ ?_ ?_ ds <;>
    simp only [IntRecord.finish, leaveBody, IntRecord.written, saveType,
      enterBody, law, Bool.false_eq_true, ↓reduceIte, empty, ctor, enum, hit, slot]

/-- The fixed scrutinee A cannot resolve to the integer local. -/
theorem apart {src} (v : Valid (graph x) "demo" src) : x ≠ "A" := by
  intro h
  subst x
  have bad : (read (graph "A") "demo").isNone = true := by decide +kernel
  rw [v.1] at bad
  contradiction


/-- The two actions preserve any incoming diagnostics. In the actual
pass the same intermediate state starts the untouched predicate suffix. -/
def Checked (x : String) (src : Source) : Prop :=
  ∃ f mo id eid st, (graph x).files = [f] ∧ Effects.models f.ast = [mo] ∧
    Check.resolveModel f.ast "demo" = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
    declarationRun (graph x) f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
    f.ast.items.flatMap headers = start x :: header x :: predicates x ∧
    st.ctors.get? "A" = some [(eid,0)] ∧ st.types[eid]? = some ⟨"E", tags⟩ ∧
    let mid := after x id eid st
    (∀ ds, (bodyLoop [start x, header x] ds).run st = .ok (ds, mid)) ∧
    Recorded x id eid mid ∧ LoopReady src.layout id (predicates x) mid ∧
    Check.defineCallables.run st = (bodyLoop (predicates x) []).run mid

theorem through_match {src} (v : Valid (graph x) "demo" src) : Checked x src := by
  obtain ⟨f, mo, hf, hm, resolved, defined, calls, st, id, sp, passes, tables,
    declared, specs, _, _, entry⟩ := define_consts v
  have file : f = (graph x).files[0]'(by change 0 < 1; decide) :=
    List.singleton_inj.mp hf.symm
  have order : f.ast.items.flatMap headers = start x :: header x :: predicates x := by
    rw [file]; rfl
  have ready := recording_start v hf entry
  rw [order] at ready
  obtain ⟨eid, layout, owner⟩ := installed hf tables
  have enum : st.types[eid]? = some ⟨"E", tags⟩ := by
    rw [specs.types, declared.types, layout]
  have ctor : st.ctors.get? "A" = some [(eid,0)] := by
    rw [specs.ctors, declared.ctors, owner]
  have noConst : st.consts.contains "A" = false := by
    rw [specs.written, declared.unchanged, tables.unchanged, file]
    change (∅ : Std.HashMap String _).contains "A" = false
    simp
  have hit := declared.owner.hit
  rw [declared.names] at hit
  have fields := (init.inputs (ready.inputs (start x) (.head _)).2.1 (outer := ⟨70,84⟩) rfl).2
  have slot : st.types[id]? = some ⟨src.layout.state, state⟩ := by
    rw [specs.types, declared.types]
    exact init.layout v hf tables hit fields
  obtain ⟨run, saved, tail⟩ := actions ready (apart v) noConst ctor enum slot []
  refine ⟨f, mo, id, eid, st, hf, hm, resolved, passes, entry, order, ctor, enum, ?_,
    saved, tail, by rw [entry.traversal, order, run]⟩
  intro ds
  have two : LoopReady src.layout id [start x, header x] st := by
    have sub : List.Sublist [start x, header x] (start x :: header x :: predicates x) :=
      .cons_cons _ (.cons_cons _ (List.nil_sublist _))
    exact ⟨ready.scope, ready.pending, ready.record, ready.mono, ready.ordered.sublist sub,
      fun k mem => ready.inputs k (sub.subset mem),
      fun k mem => ready.clear k (sub.subset mem)⟩
  obtain ⟨both, _, done⟩ := actions two (apart v) noConst ctor enum slot ds
  exact both.trans (bodyLoop_nil _ ds done.pending)

end Capture

theorem Witness.capture_match :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.Checked "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.through_match valid⟩

end Pipeline.Surface.Tr.Fragment

