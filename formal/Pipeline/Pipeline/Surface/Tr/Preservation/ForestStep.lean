import Pipeline.Surface.Tr.Preservation.BodyBudget
import Pipeline.Surface.Tr.Preservation.ChoiceShape
import Pipeline.Surface.Tr.Preservation.ScalarSafety

/-! # Experimental F0019 / #249, ordered choices with state-dependent leaves

Unlike the reset-only safety criterion, step agreement quantifies over every
receiver. The grammar supplies syntax and type reads. Valid supplies depth.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ForestStep
open _root_.Surface TypedTLA ChoiceList ChoiceShape

variable {s : Schema} {cx : Cx} {id d k : Nat} {e : SExpr} {src : Source}

/-- A local obligation at exactly the budgets delivered by choice descent. -/
def AtArm (s : Schema) (cx : Cx) (e : SExpr) : Prop :=
  ∀ {j d k}, InputIn s [("self",.state)] j d e → 15 ≤ d+j → 2*d+10 ≤ k →
    Preserves s d k Γ cx "n" [] e

private theorem choice_step (p : Span) {es}
    (pieces : ∀ a ∈ es, Preserves s d (k+1) Γ cx "n" [] a) :
    Preserves s (d+1) (k+3) Γ cx "n" [] (anyAt p es) := by
  obtain ⟨ts, built, same⟩ := alternatives es pieces
  refine ⟨Ta.any ts, ?_, same⟩
  unfold blockTr
  rw [trBlockA.eq_def]
  simp only [anyAt, trA.eq_def, trAny.eq_def]
  unfold stepTr at built
  rw [built]
  rfl

private theorem nest (p : Span) (es) (inner : ∀ e ∈ es, AtArm s cx e) :
    AtArm s cx (anyAt p es) := by
  intro j d k input depth fuel
  have bound : j ≤ 11 := by obtain ⟨_,_,size⟩ := input; omega
  obtain ⟨d,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  obtain ⟨_,_,each⟩ := input.children
  exact choice_step p (fun a mem => inner a mem (each a mem) (by omega) (by omega))

theorem plain (layout : Layout s id cx "n") (body : Body id "n" cx Γ 4 10 [] e) :
    AtArm s cx e := by
  intro j d k input depth fuel
  obtain ⟨_,_,size⟩ := input
  obtain ⟨d,rfl⟩ : ∃ a, d = a+4 := ⟨d-4,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+10 := ⟨k-10,by omega⟩
  exact (body.recombine d k body).preserves layout

/-- One selected translation, with the entire ordered list and error bit
preserved for every input, including inputs outside the reachable set. -/
theorem selected {req : InputFile} {es leaf} {st : Check.St}
    (shape : Forest leaf anyAt es) (v : Valid (graphAt req [] (choice es)) req.key src)
    (pureState : st.effects = [])
    (one : ∀ {a}, leaf a → AtArm src.layout (Capture.stepCx st) a) :
    ∃ t, stepActOf st .int src.next.resolved Γ true = .ok t ∧ ∀ n,
      Same "n" (successors src (row "n" n)) (evalActionM elabCfg (targetEnv n) t.a) := by
  obtain ⟨_,_,ran,size⟩ := step_depth v
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at ran
  obtain ⟨t,arms,rfl⟩ := ran
  have child := child_depth (x := t.size) (.head [])
  change (node [t.size]).depth + 3 ≤ 16 at size
  obtain ⟨_,_,each⟩ := choice_children (p := ⟨114,230⟩) (es := es) (r := 0) arms (by omega)
  have all := shape.all (P := AtArm src.layout (Capture.stepCx st)) one nest
  have ok : Preserves src.layout 16 1000 Γ (Capture.stepCx st) "n" [] (choice es) :=
    choice_step (k := 997) ⟨114,230⟩ (fun a mem => all a mem (each a mem) (by decide) (by decide))
  obtain ⟨a,built,agree⟩ := ok
  have decl := next_decl (ss := []) (e := choice es) v
  have role := (Witness.select_methods (i := implementation [] (choice es)) (template v)).roles.next
  refine ⟨a, ?_, fun n => ?_⟩
  · rw [selected_block (i := implementation [] (choice es)) (ss := []) (e := choice es)
      (sp := ⟨112,233⟩) v (by rw [decl]; rfl) (by rw [decl]) pureState]
    exact built
  · simp only [successors, run, role.path, entry, decl]
    exact agree (RelatedEnv.start "n" n st)

/-- Two scalar tests. Either may read the receiver or raise an arithmetic error. -/
def Comparison (id : Nat) (cx : Cx) (e : SExpr) : Prop :=
  ∃ l r p a b, e = .mk (.binary .lt l r) p ∧
    Number id cx "n" Γ 2 4 l a ∧ Number id cx "n" Γ 2 4 r b ∧
    bvAt cx l.sp = none ∧ bvAt cx r.sp = none

private theorem Comparison.guard (h : Comparison id cx e) (d k : Nat) :
    ∃ t, Guard id cx "n" Γ (d+3) (k+7) e t ∧ ∀ (s : Schema) (ρ : Locals),
      value s true (d+3) ρ none e = value s true (d+3) ρ (some .bool) e := by
  obtain ⟨l,r,p,a,b,rfl,ll,rr,vl,vr⟩ := h
  refine ⟨_, .lt p (ll.recombine d k ll) (rr.recombine d k rr) vl vr, ?_⟩
  intro s ρ
  rw [value, value]

private theorem conjunction {l r a b} (layout : Layout s id cx "n")
    (lhs : Guard id cx "n" Γ (d+3) (k+7) l a)
    (rhs : Guard id cx "n" Γ (d+3) (k+7) r b)
    (vl : bvAt cx l.sp = none) (vr : bvAt cx r.sp = none) (p : Span) :
    trAt (k+11) .empty Γ cx .bool (.mk (.binary .and l r) p) = .ok (Tm.and a b) := by
  have term : tr (k+10) .empty Γ cx (.mk (.binary .and l r) p) =
      .ok ⟨.bool,Tm.and a b⟩ := by
    rw [tr,layout.target.plain.want]
    change trBinary (k+9) .empty Γ cx .and l r = _
    rw [trBinary]
    simp only [vl,vr,lhs.translate layout,rhs.translate layout]
    rfl
  rw [trAt.eq_def]
  change (do let v ← tr (k+10) .empty Γ cx (.mk (.binary .and l r) p)
             v.at .bool "an expression") = _
  rw [term]
  rfl

private theorem shortCircuit {l r ρ η} {a b : Tm .empty Γ .bool} (p : Span)
    (il : BooleanResult (value s true d ρ none l) (evalM elabCfg .empty η a.e))
    (ir : BooleanResult (value s true d ρ (some .bool) r) (evalM elabCfg .empty η b.e)) :
    BooleanResult (value s true (d+1) ρ (some .bool) (.mk (.binary .and l r) p))
      (evalM elabCfg .empty η (Tm.and a b).e) := by
  simp only [value, Tm.and, evalM, show (_root_.Surface.BinaryOp.and == .eq) = false by rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  generalize value s true d ρ none l = x at il ⊢
  generalize evalM elabCfg .empty η a.e = y at il ⊢
  cases il with
  | error => exact .error
  | ok x =>
    cases x
    · exact .ok false
    · simp +decide [Value.sort]
      generalize value s true d ρ (some .bool) r = u at ir ⊢
      generalize evalM elabCfg .empty η b.e = v at ir ⊢
      cases ir <;> constructor

def WithPair (id : Nat) (cx : Cx) (e : SExpr) : Prop :=
  Body id "n" cx Γ 4 10 [] e ∨
    ∃ l r p stmt root tail, e = blockAt p ([.require (.mk (.binary .and l r) root) stmt], tail) ∧
      Comparison id cx l ∧ Comparison id cx r ∧ bvAt cx l.sp = none ∧ bvAt cx r.sp = none ∧
      Body id "n" cx Γ 4 10 [] tail

theorem withPair (layout : Layout s id cx "n") (h : WithPair id cx e) :
    AtArm s cx e := by
  rcases h with body | ⟨l,r,p,stmt,root,tail,rfl,left,right,vl,vr,body⟩
  · exact plain layout body
  intro j d k input depth fuel
  have bound : j ≤ 11 := by obtain ⟨_,_,size⟩ := input; omega
  obtain ⟨d,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
  obtain ⟨_,_,size⟩ := input.block
  obtain ⟨d,rfl⟩ : ∃ a, d = a+4 := ⟨d-4,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+14 := ⟨k-14,by omega⟩
  obtain ⟨a,lhs,want⟩ := left.guard d k
  obtain ⟨b,rhs,_⟩ := right.guard d k
  obtain ⟨u,trRest,rest⟩ := (body.recombine d (k+1) body).preserves layout
  have req : Preserves s (d+4) (k+12) Γ cx "n" [.require (.mk (.binary .and l r) root) stmt] tail := by
    refine ⟨Ta.req (Tm.and a b) u, ?_, fun {ρ η} env => ?_⟩
    · unfold blockTr at *
      rw [trBlockA.eq_def]
      simp only [conjunction layout lhs rhs vl vr root,trRest]
      rfl
    · have first := lhs.evaluate s env
      rw [← want] at first
      have g := shortCircuit root first (rhs.evaluate s env)
      unfold execute
      rw [statements, Ta.req, evalActionM]
      generalize value s true (d+4) ρ (some .bool) (.mk (.binary .and l r) root) = v at g ⊢
      generalize evalM elabCfg .empty η (Tm.and a b).e = w at g ⊢
      cases g with
      | error => exact ⟨[],rfl,rfl,rfl⟩
      | ok bit => cases bit
                  · exact ⟨[],rfl,rfl,rfl⟩
                  · exact rest env
  obtain ⟨act,trBody,same⟩ := req
  refine ⟨act, ?_, same⟩
  unfold blockTr
  rw [trBlockA.eq_def]
  simp only [blockAt,trA.eq_def]
  exact trBody

theorem paired {req : InputFile} {es} {st : Check.St}
    (shape : Forest (WithPair id (Capture.stepCx st)) anyAt es)
    (v : Valid (graphAt req [] (choice es)) req.key src)
    (layout : Witness.Action.Layout id (Capture.stepCx st)) :
    ∃ t, stepActOf st .int src.next.resolved Γ true = .ok t ∧ ∀ n,
      Same "n" (successors src (row "n" n)) (evalActionM elabCfg (targetEnv n) t.a) := by
  have sel := Witness.select_methods (i := implementation [] (choice es)) (template v)
  have l : Layout src.layout id (Capture.stepCx st) "n" := by
    refine ⟨sel.fields, ⟨layout.plain, ?_⟩, rfl⟩
    rw [sel.state]
    exact layout.slot
  exact selected shape v layout.plain.effects (fun h => withPair l h)

/- The two probes share the left test. Only the second right operand can fail.
The supplied table witnesses the reads of stepActOf, not a whole-front-end run. -/
def table : Check.St :=
  { mixedTable with tyAt :=
      ((∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty)
      |>.insert (0,119,129) (.def_ 1) |>.insert (0,171,181) (.def_ 1)
      |>.insert (0,135,139) (.def_ 1) |>.insert (0,158,162) (.def_ 1)
      |>.insert (0,190,200) (.def_ 1)) }

def positive : SExpr :=
  .mk (.binary .lt (.mk (.int 0) ⟨155,156⟩) (Witness.field 158)) ⟨155,164⟩

def failing : SExpr :=
  let sum := Expr.mk (.binary .add (.mk (.int 9223372036854775807) ⟨144,163⟩)
    (.mk (.int 1) ⟨164,165⟩)) ⟨144,165⟩
  .mk (.binary .lt sum (.mk (.int 0) ⟨167,168⟩)) ⟨144,168⟩

def sample (r : SExpr) : List SExpr :=
  let left := Expr.mk (.binary .lt (Witness.field 135) (.mk (.int 2) ⟨142,143⟩)) ⟨135,143⟩
  [result 119 0, anyAt ⟨130,185⟩ [branch (.mk (.binary .and left r) ⟨135,168⟩)], result 190 0]

private theorem shape {r} (h : r = positive ∨ r = failing) :
    Forest (WithPair 1 (Capture.stepCx table)) anyAt (sample r) := by
  refine .cons (.inl (.ret _ _ rfl ?_ (.lit 0 ?_))) (.fork _
    (.cons (.inr ⟨_,_,_,_,_,_,rfl,⟨_,_,_,_,_,rfl,.field (Witness.ident "n" 140) rfl rfl ?_,.lit 2 ?_,?_,?_⟩,
      ?comparison,?_,?rightSlot,.ret _ _ rfl ?_ (.lit 2 ?_)⟩) .nil)
    (.cons (.inl (.ret _ _ rfl ?_ (.lit 0 ?_))) .nil))
  case' comparison =>
    rcases h with rfl | rfl
    case' inl => refine ⟨_,_,_,_,_,rfl,.lit 0 ?_,.field (Witness.ident "n" 163) rfl rfl ?_,?_,?_⟩
    case' inr => refine ⟨_,_,_,_,_,rfl,.op _ true (.lit 9223372036854775807 ?_) (.lit 1 ?_) ?_ ?_,
        .lit 0 ?_,?_,?_⟩
  case' rightSlot => rcases h with rfl | rfl
  all_goals
    simp only [bvAt, Capture.stepCx, Cx.tyAtRec, table, mixedTable, Std.HashMap.get?_insert, Expr.sp,
      positive, failing]
    simp <;> rfl

def Matches (req : InputFile) (r : SExpr) (n : Int) (out : Raw) : Prop :=
  ∃ src t, Valid (graphAt req [] (choice (sample r))) req.key src ∧
    stepActOf table .int src.next.resolved Γ true = .ok t ∧
    successors src (row "n" n) = out ∧ Same "n" out (evalActionM elabCfg (targetEnv n) t.a)

private theorem matches_of {req : InputFile} {r n out} (h : r = positive ∨ r = failing)
    (obs : observed (graphAt req [] (choice (sample r))) n out req.key) : Matches req r n out := by
  obtain ⟨src,v,rfl⟩ := obs
  obtain ⟨t,built,same⟩ := paired (shape h) v ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨src,t,v,built,rfl,same n⟩

theorem receiver_control (req : InputFile := .demo) :
    Matches req positive 0 ([0,0].map (row "n"), false) ∧
    Matches req positive 1 ([0,2,0].map (row "n"), false) ∧
    Matches req positive 2 ([0,0].map (row "n"), false) := by
  refine ⟨matches_of (.inl rfl) ?_,matches_of (.inl rfl) ?_,matches_of (.inl rfl) ?_⟩
  all_goals rw [observed_iff,bounded_at]; decide +kernel

theorem error_control (req : InputFile := .demo) :
    Matches req failing 1 ([0,0].map (row "n"), true) ∧
    Matches req failing 2 ([0,0].map (row "n"), false) := by
  refine ⟨matches_of (.inr rfl) ?_,matches_of (.inr rfl) ?_⟩
  all_goals rw [observed_iff,bounded_at]; decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ForestStep
