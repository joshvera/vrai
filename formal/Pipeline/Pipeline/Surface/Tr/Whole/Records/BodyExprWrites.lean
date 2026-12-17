import Pipeline.Surface.Tr.Whole.Records.BodyExprArithmetic

/-! F0019, #440. Recording at a different span preserves a flattened
intermediate, including any ordinary fallback under an instance. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {b a z : St} {x : SExpr} {w : Option Check.Ty} {d : Nat} {v y : V}
  {key : String} {u : Nat} {sp : Span}

def observations (key : String) (u : Nat) (sp : Span) (s : St) :=
  (s.tyAt.get? (u,sp.lo,sp.hi),s.monoTy.get? (key,u,sp.lo,sp.hi),
   s.wantAt.get? (u,sp.lo,sp.hi),s.monoWant.get? (key,u,sp.lo,sp.hi))

private def Keeps (p : St → Prop) {α : Type} (m : Check.M α) : Prop :=
  ∀ ⦃s v z⦄, p s → m.run s = .ok (v,z) → p z

section
variable {p : St → Prop} {α β : Type}

private theorem thenKeep {m : Check.M α} {f : α → Check.M β}
    (first : Keeps p m) (rest : ∀ x, Keeps p (f x)) : Keeps p (m >>= f) := by
  intro s v z h run
  obtain ⟨x,m,pre,post⟩ := bindRun run
  exact rest x (first h pre) post

private theorem readKeep {f : St → Check.M α}
    (rest : ∀ s, p s → Keeps p (f s)) : Keeps p (get >>= f) := by
  intro s v z h run
  exact rest s h h run

private theorem setKeep {s} (h : p s) : Keeps p (set s) := by
  intro b v z _ run
  cases run; exact h

private theorem retKeep {v : α} : Keeps p (pure v) := by
  intro b u z h run
  cases run; exact h

private theorem unitKeep : Keeps p Check.unit := by
  intro b u z h run
  cases run; exact h

private theorem modifyKeep {f : St → St} (h : ∀ s, p s → p (f s)) :
    Keeps p (modify f) := by
  intro b v z hs run
  cases run; exact h b hs

private theorem badKeep {sp msg} : Keeps p (Check.bad sp msg) := by
  intro b u z _ run
  contradiction

private theorem expectKeep {t w sp} : Keeps p (Check.expectTy t w sp) := by
  intro b v z hs run
  unfold Check.expectTy at run
  split at run
  · cases run; exact hs
  · obtain ⟨_,_,_,rest⟩ := bindRun run
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

private theorem errKeep {sp msg} : Keeps p (Check.err (α := α) sp msg) := by
  intro b u z _ run
  contradiction

end

set_option maxHeartbeats 1000000 in
/-- From the state immediately after the intrinsic body, the only raw
type or coercion slots either wrapper can change belong to this expression.
The caller can observe any instance key, including an ordinary fallback. -/
theorem Trace.otherSite (trace : Trace d b x w v a y z)
    (ne : (a.cur,x.sp.lo,x.sp.hi) ≠ (u,sp.lo,sp.hi)) :
    observations key u sp z = observations key u sp a := by
  obtain ⟨m,inner,expected,_⟩ := trace.continuation
  rw [Check.exprInnerAt,StateT.run_bind,trace.body,BodyHistory.okBind] at inner
  let p := fun (s : St) => (s.cur,x.sp.lo,x.sp.hi) ≠ (u,sp.lo,sp.hi) ∧
    observations key u sp s = observations key u sp a
  have both {f g : Check.M V} (first : Keeps p f) (second : Keeps p g)
      (h : f.run a = .ok (v,m)) (j : g.run m = .ok (y,z)) :
      observations key u sp z = observations key u sp a :=
    (second (first ⟨ne,rfl⟩ h) j).2
  refine both ?record ?meet inner expected
  case' meet =>
    cases w
    · exact retKeep
    have ok := trace.accepts _ rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  all_goals
    repeat' first | with_reducible exact retKeep
                  | with_reducible exact errKeep
                  | with_reducible exact unitKeep
                  | with_reducible apply readKeep; intro s hs
                  | with_reducible apply setKeep
                  | with_reducible refine thenKeep ?_ fun _ => ?_
                  | with_reducible exact expectKeep
                  | with_reducible exact badKeep
                  | with_reducible apply modifyKeep; intro s hs
                  | dsimp only
                  | split
    all_goals
      have other (k : String) : (k,s.cur,x.sp.lo,x.sp.hi) ≠ (key,u,sp.lo,sp.hi) :=
        fun eq => hs.1 (Prod.mk.inj eq).2
      refine ⟨hs.1,Eq.trans ?_ hs.2⟩
      simp only [observations,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,
        Std.HashMap.getElem?_insertIfNew,beq_iff_eq,hs.1,other,false_and,↓reduceIte]

variable {op : BinaryOp} {t : Check.Ty} {j : Nat}

/-- The checker input state at each operand of this chain. Only the
leftmost leaf and right operands go through the recording wrappers. -/
inductive ChainOperand (op : BinaryOp) (d : Nat) (t : Check.Ty) (b : St) :
    SExpr → St → SExpr → Option Check.Ty → Prop where
  | first {e} (atomic : sameLeft op e ≠ true) : ChainOperand op d t b e b e none
  | left {l r s a e w} (earlier : ChainOperand op d t b l a e w) :
      ChainOperand op d t b (.mk (.binary op l r) s) a e w
  | right {l r s i v a} (earlier : ArithSpine op d t i b l v a) :
      ChainOperand op d t b (.mk (.binary op l r) s) a r (some t)

/-- Only intrinsic operand effects and their actual occurrence keys
remain to be separated from the observed site. -/
def Apart (key : String) (u : Nat) (sp : Span) (op : BinaryOp) (d : Nat)
    (t : Check.Ty) (b : St) (x : SExpr) : Prop :=
  ∀ {s e w i raw a v z}, ChainOperand op d t b x s e w → d = i+2 →
    Trace i s e w raw a v z →
    (a.cur,e.sp.lo,e.sp.hi) ≠ (u,sp.lo,sp.hi) ∧
      observations key u sp a = observations key u sp s

theorem ArithSpine.otherSite (tree : ArithSpine op d t j b x v z)
    (apart : Apart key u sp op d t b x) :
    observations key u sp z = observations key u sp b := by
  induction tree with
  | leaf atomic run _ =>
    obtain ⟨_,_,_,depth,trace⟩ := traceExpr run
    obtain ⟨different,unchanged⟩ := apart (.first atomic) depth trace
    exact (trace.otherSite different).trans unchanged
  | branch left right _ _ ih =>
    have prior := ih fun pos => apart (.left pos)
    obtain ⟨_,_,_,depth,trace⟩ := traceExpr right
    obtain ⟨different,unchanged⟩ := apart (.right left) depth trace
    exact (trace.otherSite different).trans (unchanged.trans prior)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
