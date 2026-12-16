import Pipeline.Surface.Tr.FragmentLocalGuards
import Pipeline.Surface.Tr.FragmentBoolTailTr

/-! # Experimental F0019 / #248, Boolean formulas after guard-local lets -/

namespace Pipeline.Surface.Tr.Fragment.LocalGuards.Boolean
open _root_.Surface Syntax Mixed LocalTail
open CompareGuards (view)

/-- The new alternative is a nonempty sequence of integer lets ending
in a Boolean formula. Only syntax indices are existential here. -/
inductive Condition : SExpr → Prop where
  | plain {c ps flat n} (tree : GroupedFormula c ps flat [] n) : Condition c
  | block {st ss e w} (b sp) (tree : BoolTail.Tree [] (st :: ss) e w) :
      Condition (.mk (.block (.mk (st :: ss) e b)) sp)

def Conditions (ss : List SStmt) :=
  ∀ stmt ∈ ss, ∃ c q, stmt = .require c q ∧ Condition c

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ Conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ Form h

inductive Guard (s : Schema) (h : Header) : SExpr → Writes → Prop where
  | plain {c ps flat n} (tree : GroupedFormula c ps flat [] n) (small : n ≤ 16)
      (input : Input s (view h) c) : Guard s h c ⟨ps,[]⟩
  | block {st ss e w} (b sp) (tree : BoolTail.Tree [] (st :: ss) e w)
      (ok : BoolTail.Checked s (view h) [] (st :: ss) e w) :
      Guard s h (.mk (.block (.mk (st :: ss) e b)) sp) (w.mark sp .flag)

inductive Plan (s : Schema) (h : Header) (sp : Span) : List SStmt → Writes → Prop where
  | done : Plan s h sp [] ⟨[(sp,.state)],[]⟩
  | guard {c q ss u v} (head : Guard s h c u) (tail : Plan s h sp ss v) :
      Plan s h sp (.require c q :: ss) (u.thenWrite v)

variable {s : Schema} {h : Header} {ss : List SStmt} {sp p : Span} {w : Writes}
  {g : Graph} {c : SExpr}

theorem previous (old : LocalGuards.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,ss,q,outer,body,forms⟩
  · exact .inl prior
  refine .inr ⟨act,ss,q,outer,body,?_⟩
  intro stmt m
  obtain ⟨_,_,rfl,tree⟩ := forms stmt m
  refine ⟨_,_,rfl,?_⟩
  cases tree with
  | plain t => exact .plain t
  | block b sp t => exact .block b sp (BoolTail.previous t)

theorem liftChecked {ns e} (ok : Scope.Checked s h ns ss e w) :
    BoolTail.Checked s h ns ss e w := by
  induction ok with
  | done test small => exact .done (.test test) small
  | step b init small _ ih => exact .step b init small ih

theorem liftGuard (head : LocalGuards.Guard s h c w) : Guard s h c w := by
  cases head with
  | plain t small input => exact .plain t small input
  | block b sp t ok => exact .block b sp (BoolTail.previous t) (liftChecked ok)

theorem liftPlan (old : LocalGuards.Plan s h sp ss w) : Plan s h sp ss w := by
  induction old with
  | done => exact .done
  | guard head _ ih => exact .guard (liftGuard head) ih

theorem Condition.check {v} (form : Condition c) (placed : Placed h.2)
    (sig : Signature s (view h)) (val : infer s (view h) 16 false (some .bool) c = some v) :
    bindings c ≤ v.size.nodes ∧
    ∀ label, s.fields = [(label,.int)] → ∃ w, Guard s h c w := by
  cases form with
  | plain tree =>
    obtain ⟨bound,build⟩ := LocalGuards.Condition.check (.plain tree) placed sig val
    refine ⟨bound,?_⟩
    intro label fields
    obtain ⟨_,ok⟩ := build label fields
    exact ⟨_,liftGuard ok⟩
  | block b sp tree =>
    obtain ⟨_,_,eq,run,_,size⟩ := Nested.inner_input_at val
    cases eq
    obtain ⟨len,build⟩ := tree.derive (by decide) placed.guardSignature sig rfl run
    refine ⟨?_,fun label fields => ⟨_,.block b sp tree (build label fields rfl)⟩⟩
    simp only [bindings]
    omega

theorem derive {outer} (placed : Placed h.2) (sig : Signature s h) (input : BodyInput s h)
    (size : Sequential.Budget s h) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (forms : Conditions ss) :
    h.2.selfParam.isSome = true ∧ cost ss ≤ 256 ∧
      ∀ label, s.fields = [(label,.int)] → ∃ w, Plan s h sp ss w := by
  refine CompareGuards.scan placed sig input size shape Conditions
    (fun xs => ∀ label, s.fields = [(label,.int)] → ∃ w, Plan s h sp xs w)
    cost forms rfl (fun _ _ => ⟨_,.done⟩) ?_ ?_
  · intro _ _ ok
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨_,_,rfl,_⟩ := first
    exact ⟨_,_,rfl,rest⟩
  · intro c q tail v ok signature val ih
    obtain ⟨_,_,eq,form⟩ := (List.forall_mem_cons.mp ok).1
    cases eq
    obtain ⟨len,head⟩ := form.check placed signature val
    refine ⟨by rw [cost]; omega,?_⟩
    intro label fields
    obtain ⟨_,tree⟩ := head label fields
    obtain ⟨_,rest⟩ := ih label fields
    exact ⟨_,.guard tree rest⟩

theorem Guard.range (guard : Guard s h c w) (loc : Located p c) : Fits c.sp w := by
  cases guard with
  | plain tree => exact ⟨(group_positions tree loc).1,by simp [LocalRange]⟩
  | block _ _ tree =>
    obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
    have fit := tree.ranges inside
    exact ⟨enclose fit.1 sub (.inr lt),(Sequential.widen fit sub).2⟩

theorem Plan.range (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp)) :
    Fits p w := by
  induction plan generalizing p with
  | done => exact ⟨⟨List.forall_mem_singleton.mpr loc.nil.span,List.pairwise_singleton _ _⟩,
      by simp [LocalRange]⟩
  | @guard c _ _ _ _ head _ ih =>
    cases c
    obtain ⟨here,_,sub,sep,later⟩ := SuffixAt.require loc
    exact (head.range here).concat (ih later) here.span sub sep

end Pipeline.Surface.Tr.Fragment.LocalGuards.Boolean
