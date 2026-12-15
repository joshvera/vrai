import Pipeline.Surface.Tr.Preservation.GuardProgram
import Pipeline.Surface.Tr.Preservation.StrictLet

/-! # Experimental #249, the scalar request with a shadowing literal

Keep the checked initializer and both occurrences of x. Only the
literal at [153,154) varies. Recover the exact typed step so that the
lowered action and replay checks refer to the same accepted model.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
open _root_.Surface TypedTLA

def stmts (q : Int) : List SStmt := [firstLet,
  .let_ (.mk (.path (Witness.path "x" 149)) ⟨149,150⟩) none (.mk (.int q) ⟨153,154⟩) ⟨145,155⟩]

def requestFor (req : InputFile) (q : Int) := graphAt req (stmts q) useX
def request (q : Int) := requestFor .demo q

theorem original : request 2 = letGraph true := rfl

theorem distinct : request 1 ≠ letGraph true := by intro h; cases h

def sum : Term .int := Tm.add (Tm.add Capture.selfTerm (Tm.intLit 1)) (Tm.intLit 1)

def step (q : Int) : Step :=
  Ta.letAct "step.x" sum (Ta.letAct "step.x" (Tm.intLit q) (Ta.ret (varTerm (x := "step.x") rfl)))

variable {src : Source} {q : Int}

theorem fixed {req : InputFile} {ss e} (v : Valid (graphAt req ss e) req.key src) :
    initial src = ([row "n" 0], false) ∧ src.constraint.path = ["S","allowed"] ∧
    src.invariant.path = ["S","safe"] ∧ ∀ n,
      predicate src.layout src.constraint (row "n" n) = some true ∧
      predicate src.layout src.invariant (row "n" n) = some (decide (n < 2)) := by
  obtain ⟨i,c,p⟩ := fixed_selection v
  unfold initial
  rw [i,c,p]
  refine ⟨?_,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  change (match buildRecord src.layout (value src.layout true 15) []
      [(Witness.ident "n" 76,some (.mk (.int 0) ⟨79,80⟩))] with
    | some (.state r) => ([r],false)
    | _ => ([],true)) = _
  unfold buildRecord
  rw [(Witness.select_methods (i := implementation ss e) (template v)).fields]
  rfl

private theorem forms (q : Int) {id st}
    (hits : Mixed.Reads id (Capture.stepCx st) (letWrites true))
    (dispatch : Dispatch st) (names : Mixed.Names (Capture.stepCx st) letNames) :
    Body id "n" (Capture.stepCx st) Γ 16 1000 (stmts q) useX ∧
    ∀ {s}, Layout s id (Capture.stepCx st) "n" →
      blockTr Γ (Capture.stepCx st) 1000 (stmts q) useX = .ok (step q) := by
  let cx := Capture.stepCx st
  let inner := cx.bind "x"
  let last := inner.bind "x"
  let Δ := Γ.extend "step.x" .int
  have first : Number id cx "n" Γ 16 997 outerSum sum := by
    have base := hits (⟨128,132⟩,.state) (by simp [letWrites,sumWrites,flatWrites])
    refine .op _ true (.op _ true (.field (Witness.ident "n" 133) rfl rfl base)
      (.lit 1 ?_) ?_ ?_) (.lit 1 ?_) ?_ ?_
    all_goals apply dispatch; unfold Syntax.Inside; decide
  have second : Number id inner "n" Δ 16 995 (.mk (.int q) ⟨153,154⟩) (Tm.intLit q) :=
    .lit q (dispatch ⟨153,154⟩ (by unfold Syntax.Inside; decide))
  have result : Number id last "n" (Δ.extend "step.x" .int) 15 990 (Witness.ref "x" 175)
      (varTerm (x := "step.x") rfl) :=
    .read (cx := last) (Witness.ident "x" 175) (names _ (.head _)) rfl rfl
  have record := hits (⟨168,178⟩,.state) (by simp [letWrites,returned])
  constructor
  · exact .bind (Witness.ident "x" 122) _ _ _ rfl (by decide)
      (by change "step.x" ≠ "self"; decide) first
      (.bind (Witness.ident "x" 149) _ _ _ rfl (by decide)
        (by change "step.x" ≠ "self"; decide) second (.ret _ _ rfl record result))
  · intro s layout
    have l : Layout s id inner "n" := ⟨layout.fields,⟨layout.target.plain,layout.target.slot⟩,layout.self⟩
    have r : Layout s id last "n" := ⟨l.fields,⟨l.target.plain,l.target.slot⟩,l.self⟩
    exact Order.translate_bind (x := Witness.ident "x" 122) first layout
      (Order.translate_bind (x := Witness.ident "x" 149) second l
        (Witness.Action.return_field 990 (Witness.path "S" 168) (field := Witness.ident "n" 172)
          r.target rfl record (result.term r)))

theorem trace (q : Int) : Trace (stmts q) useX (letWrites true) letNames := by
  refine ⟨(let_trace true).positions,(let_trace true).paths,?_,
    fun hits dispatch names => (forms q hits dispatch names).1⟩
  intro s id st a
  exact Recording.rebind_block ⟨145,155⟩ _ 99971 (.lit q ⟨153,154⟩)
    (by intro u mem; cases mem) (by decide) a rfl

theorem accepted {req : InputFile} (v : Valid (requestFor req q) req.key src) :
    ∃ t, Corresponds (name := req.key) (requestFor req q) src (letWrites true) t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target (step q) := by
  obtain ⟨t,a,c,names,model⟩ := (trace q).replay_model v
  obtain ⟨last,id,front,_,layout,reads,_,_,_,dispatch,locals,_⟩ := (trace q).front v
  have sel := Witness.select_methods (i := implementation (stmts q) useX) (template v)
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields,⟨layout.plain,?_⟩,rfl⟩
    rw [sel.state]
    exact layout.slot
  have decl := next_decl (ss := stmts q) (e := useX) v
  have exactStep := (selected_block (st := last) (i := implementation (stmts q) useX)
    (ss := stmts q) (e := useX) (sp := ⟨112,233⟩) (template v) (by rw [decl]; rfl) (by rw [decl])
    layout.plain.effects).trans ((forms q reads.1 dispatch locals).2 l)
  refine ⟨t,c,names,?_⟩
  obtain ⟨other,_,run,_,_,_,_,_,_,kept,ty,_⟩ := c
  obtain rfl := Except.ok.inj (front.symm.trans run)
  obtain ⟨_,b,_,_,_,next,_,_,body,_⟩ := kept
  have eq : t.model.M.next = b.a := by rw [body]
  clear body
  generalize t.model.S = S at ty b next
  subst S
  obtain rfl := Except.ok.inj (next.symm.trans exactStep)
  rw [model] at eq ⊢
  change a.a = _ at eq
  exact congrArg (fun act => { Capture.target a with next := act }) eq

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
