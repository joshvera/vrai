import Pipeline.Surface.Tr.Preservation.Witness

/-! # Experimental #249, first matching arm on the two valid controls

As in mixed_step, the input recordings here are explicit witnesses, not
the conclusion of a theorem about Front.run. Exercise the translator's
actual constructor dispatch, including the body selected for each tag.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA
open Witness (ref ident path)
open Capture (stepCx)
open Witness.Action (literal return_field)

def matchTable (i : Nat) : Check.St :=
  { units := #[], model := ⟨Witness.model.name, Witness.model.span, Witness.model.entries⟩
    types := #[⟨"E", Capture.tags⟩, ⟨"S", Capture.state⟩]
    tyAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty)
      |>.insert (0,121,122) (.def_ 0)
      |>.insert (0,171,181) (.def_ 1) |>.insert (0,178,179) .int
      |>.insert (0,194,204) (.def_ 1) |>.insert (0,201,202) .int
    resAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Res).insert (0,121,122) (.ctor (.def_ 0) i) }

private abbrev env := Γ.extend "$s" (.sum .bool .bool)
private abbrev ctx (i : Nat) := stepCx (matchTable i)

private theorem plain (i : Nat) : NamedLt.Plain (ctx i).st := ⟨rfl,rfl,rfl,rfl⟩

private theorem returns (i : Nat) (lo : Nat) (n : Int) (k : Nat)
    (recorded : (ctx i).tyAtRec 0 ⟨lo,lo+10⟩ = some (.def_ 1))
    (field : (ctx i).tyAtRec 0 ⟨lo+7,lo+8⟩ = some .int) :
    trA (k+6) .empty env (ctx i) _ (Alg.act .empty .int) (Out.top .int) (result lo n) =
      .ok (Ta.ret (Tm.intLit n)) := by
  have r := return_field (k+1) (path "S" lo) (Γ := env) (cx := ctx i)
    (ownerName := "S") (key := "n") (id := 1) (field := ident "n" (lo+4))
    (sp := ⟨lo,lo+10⟩) ⟨plain i,rfl⟩ rfl recorded
    (literal k n (sp := ⟨lo+7,lo+8⟩) (plain i) field)
  rw [trBlockA.eq_def] at r
  exact r

private theorem stop (i : Nat) (k : Nat) :
    trA (k+9) .empty env (ctx i) _ (Alg.act .empty .int) (Out.top .int) disabled =
      .ok (Ta.req (Tm.boolLit false) (Ta.ret (Tm.intLit 2))) := by
  have body := returns i 171 2 k
    (by simp only [ctx, stepCx, matchTable, Cx.tyAtRec, Std.HashMap.get?_insert]; simp)
    (by simp only [ctx, stepCx, matchTable, Cx.tyAtRec, Std.HashMap.get?_insert]; simp)
  have test : trAt (k+7) .empty env (ctx i) .bool (.mk (.bool false) ⟨141,146⟩) =
      .ok (Tm.boolLit false) := by
    rw [trAt.eq_def]
    simp only [tr, (plain i).want]
    rfl
  rw [disabled, branch, trA.eq_def]
  simp only [trBlockA.eq_def, test, body]
  rfl

private def tag (b : Bool) := if b then "A" else "B"
private def index (b : Bool) : Nat := if b then 0 else 1
private def scrutinee (b : Bool) : Term (.sum .bool .bool) :=
  if b then Tm.inl .bool (Tm.boolLit false) else Tm.inr .bool (Tm.boolLit false)

private theorem dispatch (b : Bool) :
    ∃ a, blockTr Γ (ctx (index b)) 1000 [] (matching (tag b)) = .ok a ∧
      evalActionM elabCfg (targetEnv 0) a.a = (if b then [] else [.int 1], false) := by
  let i := index b
  have pts : (ctx i).payloadTys (.def_ 0) = .ok [.bool, .bool] := rfl
  have cs : (ctx i).ctorInfo (.def_ 0) = .ok [("A", []), ("B", [])] := rfl
  have read : (ctx i).checkTy (ref (tag b) 121).sp = .ok (.def_ 0) := by
    have hit : (ctx i).tyAtRec (ctx i).unit (ref (tag b) 121).sp = some (.def_ 0) := by
      cases b <;> simp only [ctx, stepCx, matchTable, Cx.tyAtRec, Std.HashMap.get?_insert,
        ref, ident, tag, _root_.Surface.Expr.sp] <;> simp <;> rfl
    rw [Cx.checkTy, hit]; rfl
  have term : tr 997 .empty Γ (ctx i) (ref (tag b) 121) =
      .ok ⟨.sum .bool .bool, scrutinee b⟩ := by
    have res : (ctx i).res (ident (tag b) 121).span = .ok (.ctor (.def_ 0) i) := by
      rw [Cx.res]
      have sp : (ident (tag b) 121).span = ⟨121,122⟩ := by cases b <;> rfl
      rw [sp]
      simp only [ctx, stepCx, matchTable, Cx.resAtRec, Std.HashMap.get?_insert]
      simp; rfl
    rw [ref, tr, (plain i).want]
    simp only [path, trPath, Bind.bind, Except.bind, res]
    erw [pts]
    cases b <;> rfl
  have fallback := returns i 194 1 991
    (by simp only [ctx, stepCx, matchTable, Cx.tyAtRec, Std.HashMap.get?_insert]; simp)
    (by simp only [ctx, stepCx, matchTable, Cx.tyAtRec, Std.HashMap.get?_insert]; simp)
  dsimp only [i] at pts cs term
  unfold blockTr matching
  rw [trBlockA.eq_def]
  simp only [trA.eq_def]
  rw [trMatchA, read]
  simp only [Bind.bind, Except.bind, term, cs, pts, flatNames, List.all_cons, List.all_nil, flatPattern,
    show (ctx (index b)).flatCtor (.def_ 0) (path "A" 125) = true from rfl,
    Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [Bind.bind, Except.bind, List.zipIdx_cons, List.zipIdx_nil,
    List.mapM_cons, List.mapM_nil, ctorArm, List.findSome?_cons, beq_self_eq_true,
    patBinds, path, ident, List.getLast?_singleton, Option.map_some,
    List.isEmpty_nil, show (some "A" == some "B") = false by decide,
    Bool.false_eq_true, Option.map_none, ↓reduceIte, pure, Except.pure]
  erw [stop i 988, fallback]
  refine ⟨_, rfl, ?_⟩
  cases b <;> rfl

def MatchCase (req : InputFile) (x : String) (i : Nat) (ns : List Int) : Prop :=
  ∃ src a, Valid (graphAt req [] (matching x)) req.key src ∧
    stepActOf (matchTable i) .int src.next.resolved Γ true = .ok a ∧
    successors src (row "n" 0) = (ns.map (row "n"), false) ∧
    evalActionM elabCfg (targetEnv 0) a.a = (ns.map Val.int, false)

theorem match_steps (req : InputFile) : MatchCase req "A" 0 [] ∧ MatchCase req "B" 1 [1] := by
  suffices both : ∀ b, MatchCase req (tag b) (index b) (if b then [] else [1]) from
    ⟨both true, both false⟩
  intro b
  have obs : observed (graph [] (matching (tag b))) 0
      ((if b then [] else [1]).map (row "n"), false) := by
    cases b
    · exact first_arm.2
    · exact first_arm.1
  obtain ⟨src,v,out⟩ := obs
  obtain ⟨a,built,ev⟩ := dispatch b
  refine ⟨src,a,reselect req v,?_,out,?_⟩
  · have next := next_decl v
    exact (selected_block (i := implementation [] (matching (tag b))) (st := matchTable (index b))
      (ss := []) (e := matching (tag b)) (sp := ⟨112,233⟩) v (by rw [next]; rfl)
      (by rw [next]) rfl).trans built
  · cases b <;> exact ev

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
