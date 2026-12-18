import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoots
import Pipeline.Surface.Tr.Whole.Records.BodyFamilySound

/-! F0019, #440. The checker's else-if loop enters each sibling after
checking the preceding block, with the original lexical environment
and the updated recording. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (RequestRoots AtTypeScan Scanned)
open BodyExpr.Lexical (From)

namespace Branches
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private theorem head (n : Nat) (x : SStmt) (r : St) :
    From true r (Check.stepStmtAt n x) := by
  cases n with
  | zero => rw [Check.stepStmtAt.eq_1]; lexical_effect
  | succ n =>
    have ih := BodyExpr.Lexical.step n
    rw [Check.stepStmtAt.eq_def]
    dsimp -zeta only
    lexical_effect

private structure Nested (n : Nat) : Prop where
  block : ∀ a b, BodyExpr.Lexical.Safe (Check.stepBlockAt n a b)
  branch : ∀ a b, BodyExpr.Lexical.Safe (Check.stepBranchAt n a b)
  action : ∀ a b, BodyExpr.Lexical.Safe (Check.stepAt n a b)

private theorem nested (n : Nat) : Nested n := by
  induction n with
  | zero =>
    constructor
    · intros; rw [Check.stepBlockAt.eq_1]; lexical_effect
    · intros; rw [Check.stepBranchAt.eq_1]; lexical_effect
    · intros; rw [Check.stepAt.eq_1]; lexical_effect
  | succ n prev =>
    have ih := BodyExpr.Lexical.step n
    have stmt := head n
    obtain ⟨block,branch,action⟩ := prev
    constructor
    · intros; rw [Check.stepBlockAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.stepBranchAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.stepAt.eq_def]; dsimp -zeta only; lexical_effect

theorem blockPreserves {d body state b z}
    (run : (Check.stepBlockAt d body state).run b = .ok ((),z)) :
    BodyExpr.Preserves b z := by
  have lex := ((nested d).block body state).run run
  have eff := ((BodyHistory.Pass.step d).stepBlockAt body state).run (b := true) run
  exact ⟨lex.1,eff.cur,lex.2,eff.record,eff.staticOnly⟩

variable {st b z m a : St} {rs : RequestRoots st} {S σ : Ty} {Γ : TyEnv} {c : Cx}
  {d j n l : Nat} {e test no : SExpr} {yes : _root_.Surface.Block} {sp : Span} {v : V}

/-- The same selected action and final state are retained down the
else chain. The siblings spend translation fuel, but the checker calls
each test and yes block at the original depth. -/
inductive Path (rs : RequestRoots st) (S : Ty) (Γ : TyEnv) (c : Cx) (d : Nat) (z : St) :
    Nat → Nat → St → SExpr → Prop where
  | root {b e n : _}
      (here : ActionReached rs (d+1) rs.state b [] e z n Γ c (Alg.act .empty S) (Out.top S))
      (pending : BodySound.PendingStep d b e) : Path rs S Γ c d z n 1000 b e
  | next {n l b test yes no sp v m a : _}
      (prev : Path rs S Γ c d z (n+1) (l+1) b (.mk (.if_ test yes (some no)) sp))
      (guard : (Check.exprAt d test (some .bool)).run b = .ok (v,m))
      (body : (Check.stepBlockAt d yes rs.state).run m = .ok ((),a)) :
      Path rs S Γ c d z n l a no

theorem Path.frame (modes : BodySound.Modes) (selected : BodyLimits.roots st = .ok rs)
    (p : Path rs S Γ c d z n l b e) : BodyExpr.Frame st b Γ c := by
  induction p with
  | root here _ => exact modes.expressionFrame selected here.site
  | next _ guard body ih =>
    exact (ih.transport (BodyExpr.exprPreserves guard)).transport (blockPreserves body)

theorem Path.scan (selected : BodyLimits.roots st = .ok rs)
    (p : Path rs S Γ c d z n l b e) : Scanned l (scanCx c) n (.action e) := by
  induction p with
  | root here _ => exact here.site.scannedTail selected
  | next _ _ _ ih =>
    obtain ⟨_,eq,_,_,scan⟩ := ih.branches
    cases eq
    exact scan

structure Last (rs : RequestRoots st) (S : Ty) (Γ : TyEnv) (c : Cx)
    (d : Nat) (z : St) (j n l : Nat) (b : St) (e : SExpr) : Prop where
  path : Path rs S Γ c d z n l b e
  depth : j = if l = 1000 then d+1 else branchDepth d e
  leaf : NonIf e
  run : (Check.stepAt j e rs.state).run b = .ok ((),z)

theorem Path.bound (p : Path rs S Γ c d z n l b e) : l ≤ 1000 := by
  induction p with
  | root => exact Nat.le_refl _
  | next _ _ _ ih => omega

/-- A block child is either a then-arm or the last block in the chain.
The final block can also be the entire pending step. -/
inductive BlockAt (rs : RequestRoots st) (S : Ty) (Γ : TyEnv) (c : Cx) (d : Nat) :
    Nat → Nat → Nat → St → _root_.Surface.Block → St → Prop where
  | yesArm {n l b t yes no sp v m a z : _}
      (prev : Path rs S Γ c d z (n+1) (l+1) b (.mk (.if_ t yes (some no)) sp))
      (guard : (Check.exprAt d t (some .bool)).run b = .ok (v,m)) :
      BlockAt rs S Γ c d d n l m yes a
  | finalArm {j n l b body sp z : _}
      (last : Last rs S Γ c d z j n l b (.mk (.block body) sp)) :
      BlockAt rs S Γ c d (j-1) (n-1) (l-1) b body z

theorem entered {u : St} (frame : BodyExpr.Frame st b Γ c)
    (enter : Check.enter.run b = .ok ((),u)) : BodyExpr.Frame st u Γ c := by
  cases enter
  refine ⟨⟨frame.scope.receiver,?_⟩,frame.finalState,frame.unit,frame.owner,frame.recording,
    frame.ordinary⟩
  intro name t info hit
  exact frame.scope.visible name t info hit

structure Forks (rs : RequestRoots st) (S : Ty) : Prop where
  condition : ∀ {Γ c d z n l b t yes no sp v m a},
    Path rs S Γ c d z (n+1) (l+1) b (.mk (.if_ t yes (some no)) sp) →
    BodyExpr.Frame st b Γ c →
    (Check.exprAt d t (some .bool)).run b = .ok (v,m) → v.ty = .bool →
    (Check.stepBlockAt d yes rs.state).run m = .ok ((),a) →
    AtTypeScan l (scanCx c) n t → ∃ t', trAt n .empty Γ c .bool t = .ok t'
  block : ∀ {Γ c d j n l b xs tail s a u w},
    BlockAt rs S Γ c d (j+1) n l b (.mk xs tail s) a →
    Check.enter.run b = .ok ((),u) → BodyExpr.Frame st u Γ c →
    (steps j rs.state xs tail).run u = .ok ((),w) → Check.leave.run w = .ok ((),a) →
    Scanned l (scanCx c) n (.block true (.mk xs tail s)) →
    ∃ r, trBlockA n .empty Γ c _ (Alg.act .empty S) (Out.top S) xs tail = .ok r

theorem Forks.nested {xs tail s} (forks : Forks rs S)
    (site : BlockAt rs S Γ c d j n l b (.mk xs tail s) a)
    (frame : BodyExpr.Frame st b Γ c)
    (run : (Check.stepBlockAt j (.mk xs tail s) rs.state).run b = .ok ((),a))
    (scan : Scanned l (scanCx c) n (.block true (.mk xs tail s))) :
    ∃ r, trBlockA n .empty Γ c _ (Alg.act .empty S) (Out.top S) xs tail = .ok r := by
  cases j with
  | zero => rw [Check.stepBlockAt.eq_1] at run; contradiction
  | succ j =>
    rw [stepBlockRun] at run
    obtain ⟨u,w,start,loop,leave⟩ := BodyHistory.scopeRun run
    exact forks.block site start (entered frame start) loop leave scan

def Ends (rs : RequestRoots st) (S : Ty) : Prop :=
  ∀ {Γ c d z j n l b e σ}, Last rs S Γ c d z j n l b e →
    Front.lay st Front.layDepth rs.state = some σ →
    LeafChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ j l n b z e

theorem chain (modes : BodySound.Modes) (selected : BodyLimits.roots st = .ok rs)
    (forks : Forks rs S) (ends : Ends rs S)
    (layout : Front.lay st Front.layDepth rs.state = some σ)
    {other : Option SExpr}
    (run : (Check.stepAt (d+1) (.mk (.if_ test yes other) sp) rs.state).run b = .ok ((),z)) :
    ∀ {n l}, Path rs S Γ c d z n l b (.mk (.if_ test yes other) sp) →
    (l = 1000 → ¬ NonIf (.mk (.if_ test yes other) sp)) →
    ChainChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ d z n l b
      (.mk (.if_ test yes other) sp) := by
  refine stepIfInduction (P := fun u x => ∀ {n l}, Path rs S Γ c d z n l u x →
    (l = 1000 → ¬ NonIf x) →
    ChainChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ d z n l u x) run ?_ ?_
  · intro u x leaf checked n l path root
    have ne : l ≠ 1000 := fun h => root h leaf
    have last : Last rs S Γ c d z (branchDepth d x) n l u x :=
      ⟨path,by simp [ne],leaf,branchRun checked⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (path.scan selected).actionRoom)
    rw [ChainChildren]
    unfold NonIf at leaf
    split
    · rename_i eq; rw [eq] at leaf; contradiction
    · rename_i eq; rw [eq] at leaf; contradiction
    · exact ends last layout
  · intro u t no block pos v m a guard body ih n l path _
    have scan := path.scan selected
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt scan.actionRoom)
    obtain ⟨j,rfl,testScan,yesScan,_⟩ := scan.branches
    obtain ⟨xs,tail,s⟩ := block
    have frame := path.frame modes selected
    rw [ChainChildren]
    intro v' m' a' test' yes' _ _
    cases Except.ok.inj (guard.symm.trans test')
    cases Except.ok.inj (body.symm.trans yes')
    exact ⟨forks.condition path frame guard (BodySound.guardType guard) body testScan,
      forks.nested (.yesArm path guard) (frame.transport (BodyExpr.exprPreserves guard)) body yesScan,
      ih (.next path guard body) (by have := path.bound; omega)⟩

open BodyLimits.Failure (boundKey CallForm visit)

theorem Last.after {u}
    (last : Last rs S Γ c d z (j+1) n l b e) (ordinary : BodyExpr.Ordinary e)
    (probe : (Check.actionCallAt j e).run b = .ok (none,u)) : l < 1000 := by
  obtain ⟨path,depth,_,_⟩ := last
  cases path with
  | root here pending =>
    simp only [↓reduceIte,Nat.succ.injEq] at depth
    subst j
    rcases pending with bad | ⟨call,w,hit⟩
    · exact False.elim (bad ordinary)
    · cases Except.ok.inj (hit.symm.trans probe)
  | next prev _ _ => have := prev.bound; omega

private theorem fallbackScan {k r args} (form : CallForm e sp r args)
    (a : BodyLimits.ScanCx) (key : boundKey a e = none)
    (scan : visit (l+1) a (k+1) (.action e) = .ok ()) :
    visit l a k (.value e) = .ok () := by
  rcases form.dispatch (d := l) (n := k) (c := a) with ⟨_,ok⟩ | ⟨_,_,_,bad⟩
  · rw [ok,key] at scan; exact scan
  · rw [bad] at scan; contradiction

theorem negativeScan (form : BodySound.CallForm e)
    (key : boundKey (scanCx c) e = none) (scan : Scanned l (scanCx c) n (.action e)) :
    Scanned (l-1) (scanCx c) (n-1) (.value e) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt scan.actionRoom)
  cases l with
  | zero => contradiction
  | succ l =>
    have shape : ∃ sp r args, CallForm e sp r args := by
      obtain ⟨kind,s⟩ := e
      cases kind <;> first | contradiction | exact ⟨_,_,_,.function⟩ | exact ⟨_,_,_,.method⟩
    obtain ⟨pos,r,args,call⟩ := shape
    exact fallbackScan (l := l) (k := k) call _ key scan

/-- A negative probe must agree with both dispatches. The scanner
reads callables and the translator reads the declaration kind. -/
structure Leaves (rs : RequestRoots st) (S : Ty) : Prop where
  negative : ∀ {Γ c d z j n l b e u},
    Last rs S Γ c d z (j+1) n l b e → l < 1000 → BodySound.CallForm e →
    (Check.actionCallAt j e).run b = .ok (none,u) →
    boundKey (scanCx c) e = none ∧ calledAction c e = none
  value : ∀ {Γ c d z j n l b e u v σ},
    Last rs S Γ c d z (j+1) n l b e → l < 1000 →
    (Check.actionCallAt j e).run b = .ok (none,u) →
    BodyExpr.Frame st u Γ c → (Check.exprAt j e (some rs.state)).run u = .ok (v,z) →
    Scanned (l-1) (scanCx c) (n-1) (.value e) →
    Front.lay st Front.layDepth v.ty = some σ → ∃ t, tr (n-1) .empty Γ c e = .ok ⟨σ,t⟩
  positive : ∀ {Γ c d z j n l b e call u sp recv args σ},
    Last rs S Γ c d z (j+1) n l b e → BodyExpr.Frame st b Γ c →
    (Check.actionCallAt j e).run b = .ok (some call,u) → Calls.CallSite e sp recv args →
    Scanned l (scanCx c) n (.action e) → Front.lay st Front.layDepth rs.state = some σ →
    calledAction c e = some (call.key,recv,args) ∧
    InlineChild .empty Γ c (n-1) (Alg.act .empty S) call.key recv args σ
  choice : ∀ {Γ c d z j n l b e σ},
    Last rs S Γ c d z j n l b e → BodyExpr.Frame st b Γ c →
    (match e.k with | .any .. | .random .. | .match_ .. => True | _ => False) →
    Scanned l (scanCx c) n (.action e) → Front.lay st Front.layDepth rs.state = some σ →
    StepTerms Γ c (Alg.act .empty S) (Out.top S) σ (n-1) e

private theorem valueLeaf
    (ordinary : BodyExpr.Ordinary e) (negative : calledAction c e = none)
    (value : ∃ t, tr (n-1) .empty Γ c e = .ok ⟨σ,t⟩) :
    LeafChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ j l n b z e := by
  unfold LeafChildren
  split
  · contradiction
  · split
    · exact fun _ _ _ => value
    · intro _ _
      obtain ⟨k,s⟩ := e
      cases k <;> first | contradiction | simp only [StepTerms,CallTerms,negative]; exact value

theorem ordinaryLeaf (modes : BodySound.Modes) (selected : BodyLimits.roots st = .ok rs)
    (children : Leaves rs S) (last : Last rs S Γ c d z (j+1) n l b e)
    (ordinary : BodyExpr.Ordinary e) (layout : Front.lay st Front.layDepth rs.state = some σ) :
    LeafChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ (j+1) l n b z e := by
  have frame := last.path.frame modes selected
  have scan := last.path.scan selected
  rcases BodyExpr.stepValue last.run ordinary with ⟨call,u,probe⟩ | ⟨u,v,probe,i,raw,mid,eq,trace⟩
  · obtain ⟨sp,recv,args,_,_,site,_⟩ := Calls.probeWrite probe
    obtain ⟨called,invoke⟩ := children.positive last frame probe site scan layout
    cases site <;> simp only [LeafChildren,BodyLimits.directValue,StepTerms,CallTerms,called] <;> exact fun _ _ => invoke
  · have after := last.after ordinary probe
    have pair : Scanned (l-1) (scanCx c) (n-1) (.value e) ∧ calledAction c e = none := by
      by_cases form : BodySound.CallForm e
      · obtain ⟨key,negative⟩ := children.negative last after form probe
        exact ⟨negativeScan form key scan,negative⟩
      · have plain : BodyLimits.directValue e.k = true := by
          obtain ⟨kind,s⟩ := e
          cases kind <;> first | rfl | exact False.elim (form trivial) | contradiction
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt scan.actionRoom)
        obtain ⟨p,rfl,seen⟩ := scan.stateValue plain
        exact ⟨seen,(BodySound.plainProbe (c := c) form probe).2.2⟩
    obtain ⟨_,_,_,read⟩ := trace.continuation
    rw [← eq] at read
    exact valueLeaf (rs := rs) ordinary pair.2 (children.value last after probe
      (frame.transport (BodyExpr.probePreserves probe)) read pair.1 (trace.expectedLayout.trans layout))

theorem ends (modes : BodySound.Modes) (selected : BodyLimits.roots st = .ok rs)
    (forks : Forks rs S) (children : Leaves rs S) : Ends rs S := by
  intro Γ c d z j n l b e σ last layout
  have run := last.run
  cases j with
  | zero => rw [Check.stepAt.eq_1] at run; contradiction
  | succ j =>
    by_cases ordinary : BodyExpr.Ordinary e
    · exact ordinaryLeaf modes selected children last ordinary layout
    have frame := last.path.frame modes selected
    have scan := last.path.scan selected
    have leaf := last.leaf
    obtain ⟨kind,s⟩ := e
    cases kind <;> try exact False.elim (ordinary trivial)
    case if_ => contradiction
    case quant q _ _ =>
      cases q <;> first | exact False.elim (ordinary trivial) | rw [Check.stepAt.eq_def] at run; contradiction
    case block q =>
      obtain ⟨xs,tail,pos⟩ := q
      rw [LeafChildren]
      exact fun body seen => forks.nested (.finalArm last) frame body seen
    all_goals
      simp only [LeafChildren,BodyLimits.directValue]
      exact fun _ _ => children.choice last frame trivial scan layout

theorem tail (modes : BodySound.Modes) (selected : BodyLimits.roots st = .ok rs)
    (forks : Forks rs S) (children : Leaves rs S)
    (here : ActionReached rs (d+1) rs.state b [] e z n Γ c (Alg.act .empty S) (Out.top S))
    (pending : BodySound.PendingStep d b e) (layout : Front.lay st Front.layDepth rs.state = some σ) :
    TailChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ d n b z e := by
  have path := Path.root here pending
  have run : (Check.stepAt (d+1) e rs.state).run b = .ok ((),z) := here.run
  have last : Ends rs S := ends modes selected forks children
  unfold TailChildren
  split
  · rename_i t yes other eq
    cases e
    cases eq
    exact chain modes selected forks last layout run path (fun _ h => h)
  · rename_i plain
    refine last (d := d) ⟨path,rfl,?_,run⟩ layout
    unfold NonIf
    split
    · rename_i eq
      exact False.elim (plain _ _ _ eq)
    · trivial

end Branches
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
