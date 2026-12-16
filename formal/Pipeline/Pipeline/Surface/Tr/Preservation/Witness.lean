import Pipeline.Surface.Tr.Preservation.Cases

/-!
# Experimental #249, inhabit the guarded-step theorem

Supply just the lookup entries that the theorem reads. This is a
non-vacuity witness for stepActOf. The executable controls separately
run the entire front end. Deriving those tables from Valid remains open.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA

def mixedTable : Check.St :=
  { units := #[], model := ⟨Witness.model.name, Witness.model.span, Witness.model.entries⟩
    types := #[⟨"E", Capture.tags⟩, ⟨"S", Capture.state⟩]
    tyAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty)
      |>.insert (0,119,129) (.def_ 1) |>.insert (0,126,127) .int
      |>.insert (0,141,160) .int |>.insert (0,163,164) .int |>.insert (0,141,164) .int
      |>.insert (0,167,168) .int
      |>.insert (0,171,181) (.def_ 1) |>.insert (0,178,179) .int }

theorem mixed_body : Body 1 "n" (Capture.stepCx mixedTable) Γ 16 1000 [] mixed := by
  apply Body.any
  intro e mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  case' inl => refine .ret _ _ rfl ?_ (.lit 1 ?_)
  case' inr => refine .block _ _ (.require _
      (.lt _ (.op _ true (.lit 9223372036854775807 ?_) (.lit 1 ?_) ?_ ?_) (.lit 0 ?_) ?_ ?_)
      (.ret _ _ rfl ?_ (.lit 2 ?_)))
  all_goals
    simp only [bvAt, Capture.stepCx, Cx.tyAtRec, mixedTable, Std.HashMap.get?_insert,
      _root_.Surface.Expr.sp]
    simp <;> rfl

theorem next_decl {req : InputFile} {ss e src} (v : Valid (graphAt req ss e) req.key src) :
    src.next.decl = { Witness.step "val" with body := .mk ss e ⟨112,233⟩ } := by
  have role := (Witness.select_methods (i := implementation ss e) (template v)).roles.next
  have mem := role.mem
  have name := role.label
  change src.next.decl ∈ [_, _, _, _] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h <;> rw [h] at name <;> first | exact h | simp [Witness.ident] at name

theorem mixed_step :
    ∃ src a, Valid (graph [] mixed) "demo" src ∧
      stepActOf mixedTable .int src.next.resolved Γ true = .ok a ∧
      (∀ n, Same "n" (successors src (row "n" n)) (evalActionM elabCfg (targetEnv n) a.a)) ∧
      expansion (successors src (row "n" 0)) = none ∧
      evalActionM elabCfg (targetEnv 0) a.a = ([.int 1], true) := by
  obtain ⟨src, v, out⟩ := mixed_error
  have step := next_decl (ss := []) (e := mixed) v
  have layout : Witness.Action.Layout 1 (Capture.stepCx mixedTable) :=
    ⟨⟨rfl,rfl,rfl,rfl⟩, rfl⟩
  obtain ⟨a, built, eq⟩ := selected_step (i := implementation [] mixed) v (by rw [step]; rfl)
    (sp := ⟨112,233⟩) (by rw [step]) layout mixed_body
  refine ⟨src, a, v, built, eq, by rw [out]; rfl, ?_⟩
  obtain ⟨ns, raw, vals, err⟩ := eq 0
  rw [out] at raw err
  obtain _ | ⟨i, _ | ns⟩ := ns <;> simp [row] at raw
  subst i
  exact Prod.ext vals err.symm

def strictTable : Check.St :=
  { mixedTable with
    tyAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty)
      |>.insert (0,128,132) (.def_ 1) |>.insert (0,128,134) .int |>.insert (0,137,138) .int
      |>.insert (0,185,195) (.def_ 1) |>.insert (0,192,193) .int }

theorem strict_body : Body 1 "n" (Capture.stepCx strictTable) Γ 16 1000
    [.require strict ⟨119,178⟩] (result 185 1) := by
  refine .require _ (.lt _ (.field (Δ := Γ) (Witness.ident "n" 133) rfl rfl ?_) (.lit 0 ?_) ?_ ?_)
    (.ret _ _ rfl ?_ (.lit 1 ?_))
  all_goals
    simp only [bvAt, Capture.stepCx, Cx.tyAtRec, strictTable, mixedTable, Witness.field,
      Std.HashMap.get?_insert,
      _root_.Surface.Expr.sp]
    simp <;> rfl

/-- The numerical boundary matters even though the altered action is
well typed. The script mutates the production result at the same site. -/
def nonStrict : Step :=
  Ta.req (Tm.le Capture.selfTerm (Tm.intLit 0)) (Ta.ret (Tm.intLit 1))

theorem strict_step :
    ∃ src a, Valid (guarded strict) "demo" src ∧
      stepActOf strictTable .int src.next.resolved Γ true = .ok a ∧
      (∀ n, Same "n" (successors src (row "n" n)) (evalActionM elabCfg (targetEnv n) a.a)) ∧
      ¬ Same "n" (successors src (row "n" 0)) (evalActionM elabCfg (targetEnv 0) nonStrict.a) := by
  obtain ⟨src,v,out⟩ := strict_boundary.1
  have step := next_decl (ss := [.require strict ⟨119,178⟩]) (e := result 185 1) v
  have layout : Witness.Action.Layout 1 (Capture.stepCx strictTable) :=
    ⟨⟨rfl,rfl,rfl,rfl⟩, rfl⟩
  obtain ⟨a,built,eq⟩ := selected_step (i := implementation _ _) v (by rw [step]; rfl)
    (sp := ⟨112,233⟩) (by rw [step]) layout strict_body
  refine ⟨src,a,v,built,eq,?_⟩
  rw [out, show evalActionM elabCfg (targetEnv 0) nonStrict.a = ([.int 1], false) by rfl]
  simp [Same]

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
