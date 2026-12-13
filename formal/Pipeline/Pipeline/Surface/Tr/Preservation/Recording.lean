import Pipeline.Surface.Tr.Preservation.Cases

/-!
# Experimental #249, guarded action recordings

Reuse #248's reverse lists of type writes. In particular the second arm
is checked in the state after the first, even when that arm will error
at execution time. These lemmas concern the checker, not evaluation.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface _root_.Surface.Check
open Mixed (save Ready)

def stepHeader (ss : List SStmt) (e : SExpr) : Header :=
  (some (Witness.ident "S" 42), { Witness.step "val" with body := .mk ss e ⟨112,233⟩ })

def returned (lo : Nat) : TypeWrites :=
  [(⟨lo,lo+10⟩,.state), (⟨lo+7,lo+8⟩,.number)]

def boundary : FieldLt :=
  ⟨⟨128,132⟩, Witness.ident "n" 133, ⟨128,134⟩, 0, ⟨137,138⟩, ⟨128,138⟩⟩

def sumTest : TypeWrites :=
  [(⟨141,168⟩,.flag), (⟨167,168⟩,.number), (⟨141,164⟩,.number),
   (⟨163,164⟩,.number), (⟨141,160⟩,.number)]

def strictWrites := returned 185 ++ boundary.marks
def mixedWrites := (returned 171 ++ sumTest) ++ returned 119

namespace Recording

variable {s : Schema} {id : Nat} {h : Header} {st : St} {ps qs : TypeWrites}

structure Slots (s : Schema) (h : Header) (id : Nat) (st : St) (ps : TypeWrites) : Prop where
  ready : Ready s h id st ps
  plain : PlainScope st
  owner : st.names.get? "S" = some (.def_ id)
  fields : s.fields = [("n",.int)]

private def push (st : St) : St :=
  {st with body := {st.body with scopes := [] :: st.body.scopes}}

private theorem Slots.pushScope (a : Slots s h id st ps) : Slots s h id (push st) ps := by
  have p := a.plain
  refine ⟨⟨⟨a.ready.scalar.layout⟩, ?_, a.ready.distinct, ?_⟩,
    ⟨p.cur,p.root,p.subs,p.structs,p.types⟩, a.owner, a.fields⟩
  · intro has
    cases a.ready.self has with
    | self present ty => exact .self present ty
  · intro w mem
    have f := a.ready.fresh w mem
    exact ⟨f.record,f.mono,f.within,f.span,f.instanceKey⟩

theorem Slots.split (a : Slots s h id st (qs ++ ps)) :
    Slots s h id st ps ∧ Slots s h id (save id (headerKey h) st ps) qs := by
  obtain ⟨left,right⟩ := a.ready.append
  have frame : let t := save id (headerKey h) st ps
               PlainScope t ∧ t.names.get? "S" = some (.def_ id) := by
    have p := a.plain
    have hit := a.owner
    clear a left right
    induction ps with
    | nil => exact ⟨p,hit⟩
    | cons w ps ih =>
      change let t := saveType (save id (headerKey h) st ps) (headerKey h) w.1 (w.2.ty id)
             PlainScope t ∧ t.names.get? "S" = some (.def_ id)
      unfold saveType
      obtain ⟨plain,owner⟩ := ih
      split <;> exact ⟨⟨plain.cur,plain.root,plain.subs,plain.structs,plain.types⟩,owner⟩
  exact ⟨⟨left,a.plain,a.owner,a.fields⟩,right,frame.1,frame.2,a.fields⟩

private theorem save_push (id : Nat) (key : String) (st : St) (ps : TypeWrites) :
    save id key (push st) ps = push (save id key st ps) := by
  induction ps with
  | nil => rfl
  | cons w ps ih =>
    change saveType (save id key (push st) ps) key w.1 _ =
      push (saveType (save id key st ps) key w.1 _)
    rw [ih]
    generalize save id key st ps = t
    cases syn : t.synthetic <;> simp [push,saveType,syn]

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem result_step (d lo : Nat) (n : Int) (a : Slots s h id st (returned lo)) :
    (stepAt (d+8) (result lo n) (.def_ id)).run st =
      .ok ((), save id (headerKey h) st (returned lo)) := by
  let r : IntRecord := ⟨Witness.ident "S" lo, ⟨lo,lo+1⟩, Witness.ident "n" (lo+4),
    n, ⟨lo+7,lo+8⟩, ⟨lo,lo+10⟩⟩
  have run := r.expr_ok d (id := id) a.plain a.owner (a.ready.scalar.slot a.fields)
    (a.ready.fresh _ (.tail _ (.head _))) (a.ready.fresh _ (.head _))
    (by change lo < lo+7; omega)
  change (stepAt (d+8) r.term (.def_ id)).run st = _
  rw [stepAt]
  simp only [IntRecord.term, Expr.k] at run ⊢
  rw [actionCallAt]
  simp only [Expr.k, StateT.run_bind, StateT.run_pure, pure_bind, run]
  rfl

private theorem strict_test (d : Nat) (a : Slots s h id st boundary.marks)
    (self : h.2.selfParam.isSome = true) :
    (exprAt (d+13) strict (some .bool)).run st =
      .ok ({ty := .bool}, save id (headerKey h) st boundary.marks) := by
  have f := a.ready.fresh
  exact boundary.expr_ok d (a.ready.self self) (a.ready.scalar.slot a.fields) rfl
    ⟨f _ (.tail _ (.tail _ (.tail _ (.head _)))), f _ (.tail _ (.tail _ (.head _))),
     f _ (.tail _ (.head _)), f _ (.head _), by decide, by decide, by decide, by decide⟩

private theorem sum_test (d : Nat) (a : Slots s h id st sumTest) :
    (exprAt (d+21) overflow (some .bool)).run st =
      .ok ({ty := .bool}, save id (headerKey h) st sumTest) := by
  have tree : LocalTail.Test "" overflow ⟨sumTest, []⟩ 3 :=
    .compare _ (.inl rfl) (.pair _ (.inl rfl) rfl (.lit 9223372036854775807 _) (.lit 1 _))
      (.lit 0 _)
  exact tree.run (d := d+18) ⟨a.ready, by simp [LocalTail.Present]⟩ (by omega)

private theorem require_result (d lo : Nat) (n : Int) (sp outer : Span) (e : SExpr)
    (a : Slots s h id st (returned lo ++ ps))
    (test : ∀ t, Slots s h id t ps →
      (exprAt (d+21) e (some .bool)).run t =
        .ok ({ty := .bool}, save id (headerKey h) t ps)) :
    (stepBlockAt (d+23) (.mk [.require e sp] (result lo n) outer) (.def_ id)).run st =
      .ok ((), save id (headerKey h) st (returned lo ++ ps)) := by
  obtain ⟨before,after⟩ := a.pushScope.split
  have req : (stepStmtAt (d+22) (.require e sp)).run (push st) =
      .ok ((), save id (headerKey h) (push st) ps) := by
    rw [stepStmtAt]
    simp only [StateT.run_bind, test _ before]
    rfl
  have tail := result_step (d+14) lo n after
  rw [save_push] at req tail
  rw [save_push] at tail
  rw [stepBlockAt,arm_scope]
  unfold push at req tail
  simp only [List.forIn_cons, List.forIn_nil, StateT.run_bind, StateT.run_pure,
    req, ok_bind, pure_bind, tail]
  rfl

theorem strict_block (d : Nat) (a : Slots s h id st strictWrites)
    (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+23) (.mk [.require strict ⟨119,178⟩] (result 185 1) ⟨112,233⟩)
       (.def_ id)).run st = .ok ((), save id (headerKey h) st strictWrites) :=
  require_result d _ _ _ _ _ a (fun _ b => strict_test (d+8) b self)

private theorem mixed_step_run (d : Nat) (a : Slots s h id st mixedWrites) :
    (stepAt (d+25) mixed (.def_ id)).run st =
      .ok ((), save id (headerKey h) st mixedWrites) := by
  obtain ⟨before,after⟩ := a.pushScope.split
  have first : (stepBranchAt (d+24) (result 119 1) (.def_ id)).run (push st) =
      .ok ((), save id (headerKey h) (push st) (returned 119)) := by
    rw [stepBranchAt]
    exact result_step (d+15) 119 1 before
  have second : (stepBranchAt (d+24) (branch overflow) (.def_ id)).run
      (save id (headerKey h) (push st) (returned 119)) =
      .ok ((), save id (headerKey h) (push st) mixedWrites) := by
    rw [stepBranchAt]
    exact require_result d 171 2 ⟨133,169⟩ ⟨131,183⟩ overflow after (fun _ b => sum_test d b)
  rw [save_push] at first
  rw [save_push,save_push] at second
  rw [stepAt]
  simp only [mixed,choice,Expr.k]
  rw [arm_scope]
  unfold push at first second
  have empty (t : St) : (bindersAt (d+24) [] false).run t = .ok (([],[]),t) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  simp only [StateT.run_bind, empty, ok_bind, List.forIn_cons, List.forIn_nil,
    first, second, StateT.run_pure, pure_bind]
  rfl

theorem mixed_block (d : Nat) (a : Slots s h id st mixedWrites) :
    (stepBlockAt (d+26) (.mk [] mixed ⟨112,233⟩) (.def_ id)).run st =
      .ok ((), save id (headerKey h) st mixedWrites) := by
  have step := mixed_step_run d a.pushScope
  rw [save_push] at step
  unfold push at step
  rw [stepBlockAt,arm_scope,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind,step]
  rfl

end Recording
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
