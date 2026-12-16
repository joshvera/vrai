import Pipeline.Surface.Tr.Preservation.GuardedPrefix

/-!
# Experimental #249, bounded induction over nested choices

The independent size check charges three levels per descent. Each descent
consumes two source expression levels, three checker calls and six units of
translation fuel. No separate limit on the list of offsets is assumed.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.Levels
open _root_.Surface LocalTail

variable {s : Schema} {ss : List SStmt} {qs : List Int} {w : Writes} {src : Source}

/-- The lower edge can move past earlier arms. Reserve the return at
168 only for depths the independent block check can reach. This lets
the original fixed-start rule discharge placement from depth alone. -/
theorem descendWithin {j g env t p m d k i lo}
    (syntaxOK : lo+4*qs.length ≤ 168 → ChoiceList.Statements g ss (lo+4*qs.length) w)
    (enums : s.enums = [("E",["A","B"])]) (ctx : Aligned env [("x",.int)])
    (input : block s true (expr s true d) env true (some .state)
      (.mk (body lo ss qs).1 (body lo ss qs).2 p) = some t)
    (budget : t.size.depth + 3*i + j ≤ 10) (lower : 143 ≤ lo)
    (room : i+qs.length ≤ 2 → lo+4*qs.length ≤ 168)
    (depth : d+2*i+j = 14) (check : m+3*i+2*j = 99968) (fuel : k+6*i+2*j = 994) :
    i+qs.length ≤ 2 ∧ Fits ⟨lo,stop qs.length⟩ (marks lo w qs) ∧
    Layer m d k (body lo ss qs) (marks lo w qs) := by
  induction qs generalizing lo i m d k env t p with
  | nil =>
    simp only [body,marks,List.length_nil,Nat.mul_zero,Nat.add_zero] at syntaxOK input room ⊢
    obtain ⟨size,_,_,step,req,loop,limit⟩ := statement_loop input
    have upper := room (by omega)
    obtain ⟨_,fits,frames,form⟩ := (syntaxOK upper).deriveAt (m := m) (k := k)
      enums step req ctx loop
      (fun z mem => Nat.lt_of_lt_of_le (limit z mem) (by omega))
      lower (by omega) (by omega) (by omega)
    exact ⟨by omega,fits,fun p a live => frames.block p a live,form⟩
  | cons q qs ih =>
    obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
    obtain ⟨m,rfl⟩ : ∃ j, m = j+3 := ⟨m-3,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ j, k = j+12 := ⟨k-12,by omega⟩
    have next : Aligned (("x",.int)::env) [("x",.int)] := by
      refine ⟨rfl,?_,(ctx.push "x").sorts⟩
      intro z hit
      simp only [List.lookup_cons] at hit ⊢
      split <;> rename_i eq <;> simp [eq] at hit ⊢
      simpa [List.lookup_cons,eq] using ctx.integers z hit
    simp only [body,shadow,shift,choiceAt] at input
    obtain ⟨v,hit,small⟩ := branch_input (binder := lo) (d := d+1) input
    have eq : lo+4+4*qs.length = lo+4*(q::qs).length := by simp; omega
    rw [← eq] at room
    simp only [List.length_cons] at room
    obtain ⟨bound,fits,inner⟩ := ih (i := i+1) (lo := lo+4) (m := m) (k := k+6)
      (by rw [eq]; exact syntaxOK) next hit (by omega) (by omega)
      (fun h => room (by omega)) (by omega) (by omega) (by omega)
    have upper := room (by omega)
    simp only [body,marks,List.length_cons]
    exact ⟨by omega,push_fit fits (by omega),inner.push q (by omega) (by omega)⟩

theorem descendStatements {g env t p m d k i lo}
    (syntaxOK : lo+4*qs.length ≤ 168 → ChoiceList.Statements g ss (lo+4*qs.length) w)
    (enums : s.enums = [("E",["A","B"])]) (ctx : Aligned env [("x",.int)])
    (input : block s true (expr s true d) env true (some .state)
      (.mk (body lo ss qs).1 (body lo ss qs).2 p) = some t)
    (budget : t.size.depth + 3*i ≤ 10) (lower : 143 ≤ lo)
    (room : i+qs.length ≤ 2 → lo+4*qs.length ≤ 168)
    (depth : d+2*i = 14) (check : m+3*i = 99968) (fuel : k+6*i = 994) :
    i+qs.length ≤ 2 ∧ Fits ⟨lo,stop qs.length⟩ (marks lo w qs) ∧
    Layer m d k (body lo ss qs) (marks lo w qs) := by
  exact descendWithin (j := 0) syntaxOK enums ctx input budget lower room depth check fuel

theorem descendAt {env t p m d k i lo} (syntaxOK : Series ss (lo+4*qs.length) w)
    (enums : s.enums = [("E",["A","B"])]) (ctx : Aligned env [("x",.int)])
    (input : block s true (expr s true d) env true (some .state)
      (.mk (body lo ss qs).1 (body lo ss qs).2 p) = some t)
    (budget : t.size.depth + 3*i ≤ 10) (lower : 143 ≤ lo)
    (room : i+qs.length ≤ 2 → lo+4*qs.length ≤ 168)
    (depth : d+2*i = 14) (check : m+3*i = 99968) (fuel : k+6*i = 994) :
    i+qs.length ≤ 2 ∧ Fits ⟨lo,stop qs.length⟩ (marks lo w qs) ∧
    Layer m d k (body lo ss qs) (marks lo w qs) := by
  exact descendStatements (g := false) (fun h => ChoiceList.Statements.of_series syntaxOK h)
    enums ctx input budget lower room depth check fuel

theorem descend {env t p m d k i lo} (syntaxOK : Series ss (lo+4*qs.length) w)
    (enums : s.enums = [("E",["A","B"])]) (ctx : Aligned env [("x",.int)])
    (input : block s true (expr s true d) env true (some .state)
      (.mk (body lo ss qs).1 (body lo ss qs).2 p) = some t)
    (budget : t.size.depth + 3*i ≤ 10) (loc : lo = 143+4*i)
    (depth : d+2*i = 14) (check : m+3*i = 99968) (fuel : k+6*i = 994) :
    i+qs.length ≤ 2 ∧ Fits ⟨lo,stop qs.length⟩ (marks lo w qs) ∧
    Layer m d k (body lo ss qs) (marks lo w qs) := by
  exact descendAt syntaxOK enums ctx input budget (by omega) (by omega) depth check fuel

theorem trace {req : InputFile} (syntaxOK : Series ss (143+4*qs.length) w) (v : Valid (modelFor req qs ss) req.key src) :
    qs.length ≤ 2 ∧ Trace [lexicalLet] (tail qs ss)
      ((writes qs w).types ++ sumWrites) (writes qs w).names := by
  obtain ⟨enums,_,run,small⟩ := step_depth v
  obtain ⟨_,hit,drop⟩ := branch_input (d := 14) (l := firstSum) (binder := 122)
    (ss := (body 143 ss qs).1) (e := (body 143 ss qs).2)
    (lo := site qs.length) (p := ⟨143,stop qs.length⟩) run
  obtain ⟨limit,fit,inner⟩ := descend (qs := qs) (i := 0) (lo := 143) (m := 99968)
    (k := 994) syntaxOK enums Aligned.start hit (by omega) rfl rfl rfl rfl
  rw [Nat.zero_add] at limit
  have both : Fits ⟨143,233⟩ (writes qs w) :=
    arms_fit fit (by decide) (by unfold site stop; omega)
  have initial : Mixed.Range ⟨89,143⟩ sumWrites := by
    constructor <;> simp [sumWrites,flatWrites,Mixed.Distinct,List.pairwise_cons,
      Syntax.Inside,Span.mk.injEq]
  refine ⟨limit,(Mixed.join .number initial both.1 (by unfold Syntax.Inside; decide)
      (by unfold Syntax.Inside; decide) (by decide)).2,
    ⟨fun x mem => Syntax.Inside.trans (b := ⟨143,233⟩) (by unfold Syntax.Inside; decide)
      (both.2.1 x mem),both.2.2⟩,?_,?_⟩
  · intro s id st a
    apply Recording.outer_run (d := 99968) _ a rfl
    intro t slot live
    exact Recording.branch_run (d := 99968) (ss := (body 143 ss qs).1) (e := (body 143 ss qs).2)
      (p := ⟨143,stop qs.length⟩) (lo := site qs.length) (sp := ⟨142,230⟩)
      (ps := (marks 143 w qs).types) (xs := (marks 143 w qs).names)
      (fun next seen => inner.run _ next seen) slot live
  · intro id st hits dispatch names
    obtain ⟨all,first⟩ := List.forall_mem_append.mp hits
    obtain ⟨_,sum⟩ := sum_form 12 988 (id := id) (first (⟨128,132⟩,.state)
      (by simp [sumWrites,flatWrites])) dispatch
    have empty : Visible [] (Capture.stepCx st) Γ := by simp [Visible]
    refine .bind (Witness.ident "x" 122) _ _ _ rfl (by decide)
      (by change "step.x" ≠ "self"; decide) sum ?_
    exact branch_form (d := 13) (k := 988) (ss := (body 143 ss qs).1) (e := (body 143 ss qs).2)
      (p := ⟨143,stop qs.length⟩) (sp := ⟨142,230⟩) (lo := site qs.length)
      (ps := (marks 143 w qs).types) (xs := (marks 143 w qs).names)
      (empty.push "x") all names (fun h u => inner.form (empty.push "x") rfl h dispatch u)

theorem accepted {req : InputFile} (syntaxOK : Series ss (143+4*qs.length) w) (v : Valid (modelFor req qs ss) req.key src) :
    qs.length ≤ 2 ∧ Resolved (name := req.key) (modelFor req qs ss) src ((writes qs w).types ++ sumWrites)
      (writes qs w).names := by
  obtain ⟨limit,proof⟩ := trace syntaxOK v
  exact ⟨limit,proof.resolved v⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.Levels
