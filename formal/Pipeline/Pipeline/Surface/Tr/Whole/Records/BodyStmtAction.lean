import Pipeline.Surface.Tr.Whole.Records.BodyStmtChain
import Pipeline.Surface.Tr.Whole.Records.BodyStmtCost

/-! F0019, #440. Translation follows the checker through the conditional
chain. Only the condition, nested blocks and final non-conditional leaf
need child proofs, each at its own checked state and scan budget. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyLimits (Scanned AtTypeScan)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {state : Check.Ty} {d l n : Nat} {b z : St} {τ : Ty}

/-- Tail calls use the same continuation lemma as bound calls.
A failed action lookup leaves a value to be returned. -/
def CallTerms (Γ : TyEnv) (cx : Cx) (alg : Alg Φ F) (τ : Ty)
    (n : Nat) (recv : Option SExpr) (e : SExpr) : Prop :=
  match calledAction cx e with
  | some (key,_,args) => InlineChild Φ Γ cx n alg key recv args τ
  | none => ∃ t, tr n Φ Γ cx e = .ok ⟨τ,t⟩

theorem callReturn {e : SExpr} {recv : Option SExpr} (accept : Handles Φ τ F alg out)
    (child : CallTerms Γ cx alg τ n recv e) :
    ∃ a, (match calledAction cx e with
      | some (key,_,args) => inlineA n Φ Γ cx F alg key recv args out
      | none => do out.k Γ (← tr n Φ Γ cx e)) = .ok a := by
  unfold CallTerms at child
  split at child
  · exact child out (fun _ _ t => handlesTerm accept t)
  · obtain ⟨t,term⟩ := child
    simp only [term,Bind.bind,Except.bind]
    exact handlesTerm accept t

/-- The other action families supply the domain, block, call or
matching terms. None is asked to translate the enclosing step. -/
def StepTerms (Γ : TyEnv) (cx : Cx) (alg : Alg Φ F) (out : Out Φ F)
    (τ : Ty) (n : Nat) (e : SExpr) : Prop :=
  match e with
  | .mk (.any bs body) _ => ∃ a, trAny n Φ Γ cx F alg out bs body = .ok a
  | .mk (.match_ scrut arms) _ => ∃ a, trMatchA n Φ Γ cx F alg out scrut arms = .ok a
  | .mk (.random x dom (.mk xs tail _)) _ =>
    ∃ σ t u, tr n Φ Γ cx dom = .ok ⟨.set σ,t⟩ ∧
      trBlock n Φ (Γ.extend (cx.name x.text) σ) (cx.bind x.text) xs tail = .ok ⟨τ,u⟩
  | .mk (.method recv _ _) _ => CallTerms Γ cx alg τ n (some recv) e
  | .mk (.call ..) _ => CallTerms Γ cx alg τ n none e
  | _ => False

theorem stepReturn {e : SExpr} (accept : Handles Φ τ F alg out)
    (child : StepTerms Γ cx alg out τ n e) :
    ∃ a, trA (n+1) Φ Γ cx F alg out e = .ok a := by
  unfold StepTerms at child
  split at child
  · rw [trA.eq_def]; exact child
  · rw [trA.eq_def]; exact child
  · obtain ⟨σ,t,u,dom,body⟩ := child
    obtain ⟨a,resume⟩ := handlesTerm accept u
    rw [trA.eq_def]
    simp only [dom,Bind.bind,Except.bind,setElem,pure,Except.pure,
      STm.at,Tm.at?,↓reduceDIte,Tm.cast,body,resume]
    exact ⟨_,rfl⟩
  · rw [trA.eq_def]; exact callReturn accept child
  · rw [trA.eq_def]; exact callReturn accept child
  · exact False.elim child

/-- Block and direct value leaves take one step in either dispatch mode.
A final else passes through stepBranchAt, which spends an additional
checker level on a non-block. It spends no extra translation fuel. -/
def LeafChildren (Γ : TyEnv) (cx : Cx) (alg : Alg Φ F) (out : Out Φ F)
    (state : Check.Ty) (τ : Ty) (d l n : Nat) (b z : St) (e : SExpr) : Prop :=
  match e with
  | .mk (.block (.mk xs tail s)) _ =>
    (Check.stepBlockAt (d-1) (.mk xs tail s) state).run b = .ok ((),z) →
    Scanned (l-1) (scanCx cx) (n-1) (.block true (.mk xs tail s)) →
    ∃ a, trBlockA (n-1) Φ Γ cx F alg out xs tail = .ok a
  | _ =>
    if BodyLimits.directValue e.k then
      ∀ v, (Check.exprAt (d-1) e (some state)).run b = .ok (v,z) →
      Scanned (l-1) (scanCx cx) (n-1) (.value e) →
      ∃ t, tr (n-1) Φ Γ cx e = .ok ⟨τ,t⟩
    else (Check.stepAt d e state).run b = .ok ((),z) →
      Scanned l (scanCx cx) n (.action e) → StepTerms Γ cx alg out τ (n-1) e

/-- On a direct return the probe neither calls a step nor checks
a receiver. The value starts in the original checker state. -/
theorem directRun {e : SExpr} (plain : BodyLimits.directValue e.k = true)
    (h : (Check.stepAt (d+1) e state).run b = .ok ((),z)) :
    ∃ v, (Check.exprAt d e (some state)).run b = .ok (v,z) := by
  rw [Check.stepAt.eq_def] at h
  dsimp only at h
  split at h <;> try contradiction
  all_goals try (rename_i eq; rw [eq] at plain; contradiction)
  obtain ⟨call,m,probe,h⟩ := bindRun h
  cases d with
  | zero => rw [Check.actionCallAt.eq_1] at probe; contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at probe
    dsimp only at probe
    split at probe <;> try (rename_i eq; rw [eq] at plain; contradiction)
    cases probe
    obtain ⟨v,u,read,last⟩ := bindRun h
    cases last
    exact ⟨_,read⟩

theorem directReturn {e : SExpr} {t : Tm Φ Γ τ}
    (plain : BodyLimits.directValue e.k = true)
    (value : tr n Φ Γ cx e = .ok ⟨τ,t⟩) (accept : Handles Φ τ F alg out) :
    ∃ a, trA (n+1) Φ Γ cx F alg out e = .ok a := by
  obtain ⟨a,resume⟩ := handlesTerm accept t
  refine ⟨a,?_⟩
  rw [trA.eq_def]
  dsimp only
  split <;> try contradiction
  simp only [value,Bind.bind,Except.bind]
  exact resume

theorem actionLeaf {e : SExpr}
    (run : (Check.stepAt d e state).run b = .ok ((),z))
    (scan : Scanned l (scanCx cx) n (.action e))
    (accept : Handles Φ τ F alg out)
    (child : LeafChildren Γ cx alg out state τ d l n b z e) :
    ∃ a, trA n Φ Γ cx F alg out e = .ok a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt scan.actionRoom)
  cases d with
  | zero => rw [Check.stepAt.eq_1] at run; contradiction
  | succ d =>
    unfold LeafChildren at child
    split at child
    · rw [Check.stepAt.eq_def] at run
      obtain ⟨j,rfl,h⟩ := scan.actionBlock
      obtain ⟨a,ok⟩ := child run h
      exact ⟨a,actionBlock _ _ ok⟩
    · split at child
      · rename_i plain
        obtain ⟨v,read⟩ := directRun plain run
        obtain ⟨j,rfl,h⟩ := scan.stateValue plain
        obtain ⟨t,ok⟩ := child v read h
        exact directReturn plain ok accept
      · exact stepReturn accept (child run scan)

def branchDepth (d : Nat) (e : SExpr) : Nat := match e.k with
  | .block _ => d
  | _ => d-1

/-- Only non-block else leaves spend a checker level before stepAt. -/
theorem branchRun {e : SExpr}
    (run : (Check.stepBranchAt d e state).run b = .ok ((),z)) :
    (Check.stepAt (branchDepth d e) e state).run b = .ok ((),z) := by
  cases d with
  | zero => rw [Check.stepBranchAt.eq_1] at run; contradiction
  | succ d =>
    rw [Check.stepBranchAt.eq_def] at run
    dsimp only at run
    unfold branchDepth
    split at run
    · rename_i block eq
      rw [eq,Check.stepAt.eq_def]
      simp only [eq]
      exact run
    · rename_i other
      split
      · rename_i eq
        exact False.elim (other _ eq)
      · exact run

private theorem elseLeaf {e : SExpr}
    (run : (Check.stepBranchAt d e state).run b = .ok ((),z))
    (scan : Scanned l (scanCx cx) n (.action e))
    (accept : Handles Φ τ F alg out)
    (child : LeafChildren Γ cx alg out state τ (branchDepth d e) l n b z e) :
    ∃ a, trA n Φ Γ cx F alg out e = .ok a := by
  exact actionLeaf (branchRun run) scan accept child

/-- The child obligations are indexed by the actual loop prefix. At
each iteration the proof for the next else starts *after* the yes
block has been checked. The two arms share the translator environment. -/
def ChainChildren (Γ : TyEnv) (cx : Cx) (alg : Alg Φ F) (out : Out Φ F)
    (state : Check.Ty) (τ : Ty) (d : Nat) (z : St) : Nat → Nat → St → SExpr → Prop
  | 0, _, _, _ => True
  | k+1, l, b, e =>
    match e.k with
    | .if_ test yes (some no) =>
      ∀ v m a,
        (Check.exprAt d test (some .bool)).run b = .ok (v,m) →
        (Check.stepBlockAt d yes state).run m = .ok ((),a) →
        AtTypeScan (l-1) (scanCx cx) k test →
        Scanned (l-1) (scanCx cx) k (.block true yes) →
        (∃ t, trAt k Φ Γ cx .bool test = .ok t) ∧
        (match yes with
          | .mk xs tail _ => ∃ r, trBlockA k Φ Γ cx F alg out xs tail = .ok r) ∧
        ChainChildren Γ cx alg out state τ d z k (l-1) a no
    | .if_ .. => True
    | _ => LeafChildren Γ cx alg out state τ (branchDepth d e) l (k+1) b z e

theorem actionChain {test yes other sp}
    (run : (Check.stepAt (d+1) (.mk (.if_ test yes other) sp) state).run b = .ok ((),z))
    (accept : Handles Φ τ F alg out) :
    ∀ n l, Scanned l (scanCx cx) n (.action (.mk (.if_ test yes other) sp)) →
      ChainChildren Γ cx alg out state τ d z n l b (.mk (.if_ test yes other) sp) →
      ∃ a, trA n Φ Γ cx F alg out (.mk (.if_ test yes other) sp) = .ok a := by
  refine stepIfInduction (P := fun u e => ∀ n l, Scanned l (scanCx cx) n (.action e) →
    ChainChildren Γ cx alg out state τ d z n l u e →
    ∃ a, trA n Φ Γ cx F alg out e = .ok a) run ?_ ?_
  · intro u e leaf checked n l scan child
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt scan.actionRoom)
    apply elseLeaf checked scan accept
    rw [ChainChildren] at child
    unfold NonIf at leaf
    split at child
    · rename_i eq; rw [eq] at leaf; contradiction
    · rename_i eq; rw [eq] at leaf; contradiction
    · exact child
  · intro u t no block pos v m a cond body ih n l scan child
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt scan.actionRoom)
    obtain ⟨j,rfl,testScan,yesScan,noScan⟩ := scan.branches
    obtain ⟨xs,tail,s⟩ := block
    rw [ChainChildren] at child
    obtain ⟨⟨_,testOk⟩,⟨_,yesOk⟩,rest⟩ := child v m a cond body testScan yesScan
    obtain ⟨_,noOk⟩ := ih k j noScan rest
    exact ⟨_,actionIf s pos testOk yesOk noOk⟩

def TailChildren (Γ : TyEnv) (cx : Cx) (alg : Alg Φ F) (out : Out Φ F)
    (state : Check.Ty) (τ : Ty) (d n : Nat) (b z : St) (e : SExpr) : Prop :=
  match e.k with
  | .if_ .. => ChainChildren Γ cx alg out state τ d z n 1000 b e
  | _ => LeafChildren Γ cx alg out state τ (d+1) 1000 n b z e

/-- The request-level tailIH. Scan, checker execution, result layout
and the continuation all come from the same reached empty suffix. -/
theorem ActionReached.translateTail {st : St} {rs : BodyLimits.RequestRoots st} {e : SExpr}
    (selected : BodyLimits.roots st = .ok rs)
    (here : ActionReached rs (d+1) state b [] e z n Γ cx alg out)
    (children : ∀ σ, Front.lay st Front.layDepth state = some σ →
      TailChildren Γ cx alg out state σ d n b z e) :
    ∃ a, trA n Φ Γ cx F alg out e = .ok a := by
  have run : (Check.stepAt (d+1) e state).run b = .ok ((),z) := here.run
  have scan : Scanned 1000 (scanCx cx) n (.action e) := here.site.scannedTail selected
  obtain ⟨σ,layout,accept⟩ := here.continuation
  have child := children σ layout
  unfold TailChildren at child
  split at child
  · rename_i test yes other eq
    cases e
    cases eq
    exact actionChain run accept n 1000 scan child
  · exact actionLeaf run scan accept child

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
