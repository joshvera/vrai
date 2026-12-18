import Pipeline.Surface.Tr.Whole.Records.BodyStmtBoundary
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRhsSlots

/-! F0019, #440. Apply shared recording rules to the checked heads on
either side of an initializer, keeping the expression call out of both. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots
open BodyLimits.Occurrence
open BodyQuant (wantPolicy)

variable {k : Focus} {act : Bool} {d n : Nat} {b u z a finish : St}
  {tail e : SExpr} {ret : Check.Ty} {out : Option V} {xs : List SStmt}
  {p : _root_.Surface.Pattern} {ann : Ann} {w : Option Check.Ty} {v : V} {s : Span}

abbrev Across (k : Focus) := Carries (wantPolicy k.key) (Active k)

/-- Only the surrounding calls require disjoint syntax. A negative
probe may check the receiver before returning control to the value
checker. Its children are separate even at a live parent. -/
structure LocalRules (k : Focus) : Prop where
  head : ∀ {act : Bool} {d stmt}, Good k stmt →
    Walks (wantPolicy k.key) k (if act then Check.stepStmtAt d stmt else binding d stmt)
  expr : ∀ {d x w}, Good k x → Walks (wantPolicy k.key) k (Check.exprAt d x w)
  step : ∀ {d x ret}, Good k x → Walks (wantPolicy k.key) k (Check.stepAt d x ret)
  ty : ∀ {d t}, Good k t → Walks (wantPolicy k.key) k (Check.tyAt d t)
  inst : ∀ {d base ts loc}, Good k ts →
    Walks (wantPolicy k.key) k (Check.instGenericAt d base ts loc)
  ensure : ∀ {d id}, Walks (wantPolicy k.key) k (Check.ensureMonoAt d id)

private theorem methodCalls {recv args} (rules : LocalRules k)
    (children : Calls.Children (some recv) args b a)
    (good : Good k recv) (others : Good k args) : Across k b a := by
  generalize hr : some recv = opt at children
  induction children with
  | refl => exact Carries.refl _
  | receiver eq run =>
    cases Option.some.inj (hr.trans eq)
    exact rules.expr good run
  | argument mem run => exact rules.expr (others _ mem) run
  | ensure run => exact rules.ensure run
  | trans _ _ ih jh => exact ih.trans jh

/-- Direct misses are read-only. Generic misses can instantiate a type,
and method misses can check the receiver and force its implementation. -/
theorem LocalRules.probe (rules : LocalRules k) (good : Good k e.k)
    (test : (Check.actionCallAt d e).run b = .ok (none,a)) : Across k b a := by
  by_cases plain : NonCall e
  · cases RhsSlots.noProbe plain test
    exact Carries.refl _
  obtain ⟨kind,outer⟩ := e
  cases kind <;> try exact False.elim (plain trivial)
  case method recv name args =>
    have parts := Good.takeExprKind_method good
    exact methodCalls rules (Calls.negativeMethod test) parts.1 parts.2
  case call fn args =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨kind,loc⟩ := fn
      cases kind
      case path =>
        cases Calls.negativeDirect test
        exact Carries.refl _
      case genericPath p ts member =>
        cases member with
        | none =>
          rw [Check.actionCallAt.eq_def] at test
          cases test
          exact Carries.refl _
        | some mem =>
          have types := Good.takeExprKind_genericPath
            (Good.ofMk (Good.takeExprKind_call good).1)
          rcases Calls.negativeGeneric test with rfl | ⟨_,_,_,inst,rfl | ⟨_,_,ensure⟩⟩
          · exact Carries.refl _
          · exact rules.inst types inst
          · exact (rules.inst types inst).trans (rules.ensure ensure)
      all_goals
        rw [Check.actionCallAt.eq_def] at test
        cases test
        exact Carries.refl _

theorem remaining (rules : LocalRules k)
    (trace : Suffixes d ret tail finish act out b xs)
    (apart : Slots.Apart k.key.span (suffixSites n xs tail)) : Across k b finish := by
  induction trace with
  | value run =>
    rw [suffixNil] at apart
    exact rules.expr (child.expr fun _ => apart) run
  | action run =>
    rw [suffixNil] at apart
    exact rules.step (child.expr fun _ => apart) run
  | cons run _ _ ih =>
    rw [suffixCons] at apart
    obtain ⟨first,rest⟩ := apart.seq growsStmt growsSuffix
    exact (rules.head (child.stmt fun _ => first) run).trans (ih rest)

/-- Binding writes change only the lexical scopes, including the
checker-generated slots in destructuring patterns. -/
theorem installed (k : Focus) (b : St) (ws : List BodyBindings.Write) :
    Across k b (ws.foldl BodyBindings.push b) := by
  induction ws generalizing b with
  | nil => exact Carries.refl _
  | cons x xs ih =>
    have one : Across k b (BodyBindings.push b x) := by
      intro active
      refine ⟨⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩,?_⟩
      refine .checked (f := modify (fun s => BodyBindings.push s x)) (y := ()) rfl ?_
      intro _ _ _ run
      cases run
      exact ⟨rfl,rfl⟩
    exact one.trans (ih _)

private theorem annotation (rules : LocalRules k) (good : Good k ann)
    (run : (ann.mapM (Check.tyAt d)).run b = .ok (w,z)) : Across k b z := by
  cases ann with
  | none => cases run; exact Carries.refl _
  | some t =>
    rw [Option.mapM_some,← bind_pure_comp] at run
    obtain ⟨_,_,ty,ret⟩ := bindRun run
    cases ret
    exact rules.ty (good t rfl) ty

private theorem beginRhs (rules : LocalRules k) (good : Good k ann) (sep : Good k e.k)
    (start : BeforeRhs (p := p) act d b ann e w z) : Across k b z := by
  cases act
  · exact annotation rules good start
  obtain ⟨_,_,read,test⟩ := start
  exact (annotation rules good read).trans (rules.probe sep test)

/-- The cut follows the same heads as the checked suffix. The two
pieces are independent of what the expression writes in between. -/
structure Window (act : Bool) (d : Nat) (b : St) (xs : List SStmt) (tail e : SExpr)
    (z u : St) : Prop where
  slot : ∀ ret, SlotInSuffix e u ret tail act d b xs
  sides : ∀ {k : Focus} {n ret finish out}, LocalRules k → k.key.span = e.sp →
    Room e.sp (suffixSites n xs tail) 1 →
    Suffixes d ret tail finish act out b xs → Across k b z ∧ Across k u finish

theorem Window.before {stmt}
    (head : (if act then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),a))
    (site : Window act d a xs tail e z u) :
    Window act d b (stmt :: xs) tail e z u where
  slot ret := .next head (site.slot ret)
  sides := by
    intro k n ret finish out rules same room trace
    rw [suffixCons] at room
    obtain ⟨front,rest⟩ := room.split growsStmt (costSlot (site.slot ret))
    have free := front.none growsStmt
    rw [← same] at free
    cases trace with
    | cons run _ more =>
      rw [head] at run
      cases run
      obtain ⟨pre,post⟩ := site.sides rules same rest more
      exact ⟨(rules.head (child.stmt fun _ => free) head).trans pre,post⟩

theorem Window.binding
    (ordinary : ∀ path fn name arg, e.k = .call (.mk (.path path) fn) [.mk name arg] →
      Check.pathText path ≠ "one_of" ∨ act = false)
    (start : BeforeRhs (p := p) act d b ann e w z)
    (run : (Check.exprAt d e w).run z = .ok (v,u)) :
    Window act (if act then d+1 else d) b (.let_ p ann e s :: xs) tail e z u where
  slot := by
    intro ret
    cases act
    · exact .value start run
    obtain ⟨_,_,read,test⟩ := start
    exact .step (fun _ _ _ _ eq => (ordinary _ _ _ _ eq).resolve_right (by decide)) read test run
  sides := by
    intro k n ret finish out rules same room trace
    rw [suffixCons,statements] at room
    have opt := growsOpt (sp := e.sp) (o := ann)
      (f := fun t => BodyLimits.Occurrence.visit n (.ty t)) fun _ => growsVisit
    have pair := Cost.seq opt (costRoot n e)
    obtain ⟨head,rest⟩ := room.split (Cost.seq growsVisit pair) growsSuffix
    obtain ⟨annRoom,inner⟩ := (head.split growsVisit pair).2.split opt (costRoot n e)
    have first := annRoom.none opt
    have last := rest.none growsSuffix
    rw [← same] at first last
    have good : Good k ann := fun _ i => child.ty fun _ => first.opt _ i
    refine ⟨beginRhs rules good (Slots.children inner same) start,?_⟩
    cases act <;> simp only [Bool.false_eq_true,↓reduceIte] at trace
    · cases trace with
      | cons _ hd more =>
        cases hd with
        | value read rhs _ post _ =>
          change (ann.mapM (Check.tyAt d)).run b = .ok (w,z) at start
          rw [start] at read
          cases read
          rw [run] at rhs
          cases rhs
          apply Carries.trans _ (remaining rules more last)
          rw [post]
          exact installed _ _ _
    · obtain ⟨_,_,read,probe⟩ := start
      cases trace with
      | cons _ hd more =>
        cases hd with
        | step check intro post =>
          rw [read] at check
          cases check
          cases intro with
          | action test | destruct test => rw [probe] at test; cases test
          | choice draw one =>
            obtain ⟨_,eq⟩ := draw
            exact False.elim (((ordinary _ _ _ _ eq).resolve_right (by decide)) one)
          | value test rhs _ =>
            rw [probe] at test
            cases test
            rw [run] at rhs
            cases rhs
            apply Carries.trans _ (remaining rules more last)
            rw [post]
            exact installed _ _ _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
