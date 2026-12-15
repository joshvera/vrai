import Pipeline.Surface.Tr.Preservation.Supported

/-!
# Experimental #249, integer prefixes from statement syntax

Synthesize the write transformer from syntax alone. Only a bare initializer
can get its sort from a constructor or the receiver. Check it in the incoming
environment even when the new binding is never read. Validity still supplies
the successful source walk, including both operands of each comparison.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail

private structure TraceOf (e : SExpr) where
  direct : Writes
  flat : Writes
  depth : Nat
  tree : Operand e direct flat depth

private def combine {l r} {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (a : TraceOf l) (b : TraceOf r) :
    TraceOf (.mk (.binary op l r) sp) :=
  if same : leftChain op l = true then
    ⟨_,_,_,.more sp arith same a.tree b.tree⟩
  else
    ⟨_,_,_,.pair sp arith (Bool.eq_false_iff.mpr same) a.tree b.tree⟩

private def operandTrace : (e : SExpr) → Option (TraceOf e)
  | .mk (.path ⟨[x],p⟩) sp => some ⟨_,_,_,.use ⟨x,p,sp⟩⟩
  | .mk (.int v) sp => some ⟨_,_,_,.lit v sp⟩
  | .mk (.unary .neg (.mk (.int v) p)) sp => some ⟨_,_,_,.negative v p sp⟩
  | .mk (.binary .add l r) sp => do
    return combine sp (.inl rfl) (← operandTrace l) (← operandTrace r)
  | .mk (.binary .sub l r) sp => do
    return combine sp (.inr rfl) (← operandTrace l) (← operandTrace r)
  | _ => none

private def bareOK (env : Env) : SExpr → Bool
  | .mk (.path ⟨[x],_⟩) _ => decide (env.lookup x.text = some .int)
  | _ => true

private theorem bindOperand {s d env out ss f p pat stmt e} (x : Ident) (src : x.text ≠ "self")
    (a : TraceOf e) (ok : bareOK env e = true)
    (rest : IntegerPrefix s d ((x.text,.int)::env) out ss f) :
    IntegerPrefix s d env out (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)
      (fun u => a.direct.thenWrite (f u)) := by
  obtain ⟨_,_,_,tree⟩ := a
  have operand := tree
  cases tree with
  | use r => exact .copy x src r (of_decide_eq_true ok) rest
  | pair _ arith | more _ arith =>
    exact .bind x src operand (fun _ run => (sum_input arith run).1) rest
  | lit | negative =>
    refine .bind x src operand ?_ rest
    intro t run
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,_,rfl⟩ := run
      rfl

private structure Plan (env : Env) (ss : List SStmt) where
  out : Env
  writes : Writes → Writes
  sound : ∀ s d, IntegerPrefix s d env out ss writes

private def scan (env : Env) : (ss : List SStmt) → Option (Plan env ss)
  | [] => some ⟨env,id,fun _ _ => .finish⟩
  | .let_ (.mk (.path ⟨[x],_⟩) _) none e _ :: ss =>
    if h : x.text ≠ "self" ∧ bareOK env e = true then do
      let a ← operandTrace e
      let tail ← scan ((x.text,.int)::env) ss
      return ⟨tail.out,_,fun s d => bindOperand x h.1 a h.2 (tail.sound s d)⟩
    else none
  | .require (.mk (.binary .lt l r) sp) _ :: ss => do
    let a ← operandTrace l
    let b ← operandTrace r
    let tail ← scan env ss
    return ⟨tail.out,_,fun s d => .check (.compare sp (.inl rfl) a.tree b.tree) (tail.sound s d)⟩
  | _ => none

/-- No schema, source inference result or checker table enters this test. -/
def prefixTrace (env : Env) (ss : List SStmt) : Option (Env × (Writes → Writes)) :=
  (scan env ss).map fun a => (a.out,a.writes)

theorem IntegerPrefix.ofSyntax {env ss out f s d} (ok : prefixTrace env ss = some (out,f)) :
    IntegerPrefix s d env out ss f := by
  obtain ⟨a,_,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact a.sound s d

/-- Compute and guarded-read arms share the same return. Only the block
tail sees the new environment. The sibling keeps the incoming one. -/
theorem Supported.returnX {s legacy env out d lo hi pos ss f es w room}
    (ok : prefixTrace env ss = some (out,f)) (rest : Supported s legacy env (d+1) es w room) :
    Supported s legacy env (d+1) (blockAt ⟨lo,hi⟩ (ss,readX pos) :: es)
      ((f (localResult pos)).thenWrite w) (pos+10 < hi ∧ room) :=
  .named "x" (by unfold LocalName; decide) (.ofSyntax ok) rest

theorem Supported.accepted {req : InputFile} {es w room src}
    (tree : Supported src.layout true [("x",.int),("self",.state)] 15 es w room)
    (v : Valid (modelFor req es) req.key src) :
    room ∧ Arms 143 es w ∧ 1 ≤ es.length ∧ es.length ≤ 8 ∧
      Resolved (name := req.key) (modelFor req es) src (w.types ++ sumWrites) w.names := by
  obtain ⟨bounds,arms,min,max,step⟩ := tree.trace v
  exact ⟨bounds,arms rfl,min,max,step.resolved v⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
