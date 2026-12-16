import Pipeline.Surface.Tr.FragmentJointRun

/-! # Experimental F0019 / #248, contextual groups in integer comparisons -/

namespace Pipeline.Surface.Tr.Fragment.Wrapped
open _root_.Surface Mixed LocalTail Sequential
open Operands (sizes_of charge)

/-- Grouping preserves an integer anchor, but a group by itself is
not evidence of integer type. A grouped path might still be a tag. -/
inductive Fixed (ns : List String) : SExpr → Prop where
  | base {e} (old : Operands.Fixed ns e) : Fixed ns e
  | group {e} (body sp) (inner : Fixed ns e) : Fixed ns (.mk (.block (.mk [] e body)) sp)

inductive Form (s : Schema) (h : Header) (ns : List String) : SExpr → Prop where
  | base {e} (old : Joint.Form s h .operand ns True e) : Form s h ns e
  | group {e} (body sp) (inner : Form s h ns e) : Form s h ns (.mk (.block (.mk [] e body)) sp)
  | arith {l r} {op : _root_.Surface.BinaryOp} (sp : Span)
      (kind : op = .add ∨ op = .sub) (left : Form s h ns l) (right : Form s h ns r) :
      Form s h ns (.mk (.binary op l r) sp)

inductive Body (s : Schema) (h : Header) : List String → List SStmt → SExpr → Prop where
  | old {ns ss e} (body : Joint.Body s h ns ss e) : Body s h ns ss e
  | step (b : Sequential.Binding) {ns ss e}
      (init : Joint.Form s h .value ns (Stack.Need False b.binder.text ss e) b.value)
      (rest : Body s h (b.binder.text :: ns) ss e) : Body s h ns (b.stmt :: ss) e
  | compare {ns l r} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq ∧ (Fixed ns l ∨ Fixed ns r))
      (left : Form s h ns l) (right : Form s h ns r) :
      Body s h ns [] (.mk (.binary op l r) sp)

/-- The source depth indexes both probes. Only the context test passes
through empty groups. Literal deferral inspects the outer syntax. -/
def order (d : Nat) (l r : SExpr) (u v : Writes) :=
  if (literalForm l && !literalForm r && !needsContext d r) ||
      (needsContext d l && !needsContext d r) then v.thenWrite u else u.thenWrite v

def start (d : Nat) (op : _root_.Surface.BinaryOp) (l r : SExpr) (u v : Writes) :=
  if op == .add then u.thenWrite v else order d l r u v

/-- The depth before entering the operand is positive even for an
ungrouped leaf. Each wrapper consumes one unit of source depth. -/
inductive Trace (s : Schema) (h : Header) (ns : List String) :
    Nat → SExpr → Writes → Writes → Nat → Prop where
  | base {d e w flat n} (old : Joint.Trace s h .operand ns e w flat n) :
      Trace s h ns (d+1) e w flat n
  | group {d e w flat n} (body sp) (inner : Trace s h ns d e w flat n) :
      Trace s h ns (d+1) (.mk (.block (.mk [] e body)) sp) (w.mark sp .number) ⟨[],[]⟩ (n+1)
  | pair {d l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
      (left : Trace s h ns d l u lf a) (right : Trace s h ns d r v rf b) :
      Trace s h ns (d+1) (.mk (.binary op l r) sp) ((order d l r u v).mark sp .number)
        (start d op l r u v) (max a b + 1)
  | more {d l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
      (left : Trace s h ns d l u lf a) (right : Trace s h ns d r v rf b) :
      Trace s h ns (d+1) (.mk (.binary op l r) sp) ((lf.thenWrite v).mark sp .number)
        (lf.thenWrite v) (max a b + 1)

inductive Test (s : Schema) (h : Header) (ns : List String) : SExpr → Writes → Nat → Prop where
  | compare {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq)
      (left : Trace s h ns 15 l u lf a) (right : Trace s h ns 15 r v rf b) :
      Test s h ns (.mk (.binary op l r) sp) ((order 15 l r u v).mark sp .flag) (max a b + 1)

inductive Checked (s : Schema) (h : Header) :
    List String → List SStmt → SExpr → Writes → Nat → Prop where
  | old {ns ss e w n} (ok : Joint.Checked s h ns ss e w n) : Checked s h ns ss e w n
  | done {ns e w n} (test : Test s h ns e w n) : Checked s h ns [] e w n
  | step (b : Sequential.Binding) {ns ss e u v i j} (init : Joint.Trace s h .value ns b.value u ⟨[],[]⟩ i)
      (rest : Checked s h (b.binder.text :: ns) ss e v j) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v) (max i j + 1)

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt}
  {e : SExpr} {outer : Span}

theorem Fixed.integer (fixed : Fixed ns e) {label d want t}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (run : expr s h.1.isSome d (Sequential.locals h ns) false want e = some t) :
    t.ty = .int := by
  induction fixed generalizing d t with
  | base old => exact old.integer placed sig kind fields lim run
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,child,ty,_⟩ := Copy.group_input run
      exact ty.trans (ih (by omega) child)

theorem Form.derive (form : Form s h ns e) {label d t}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (run : expr s h.1.isSome d (Sequential.locals h ns) false none e = some t)
    (num : t.ty = .int) : ∃ w flat n, Trace s h ns d e w flat n ∧ n ≤ t.size.nodes + 16 := by
  induction form generalizing d t with
  | base old =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,tree,small⟩ := old.derive placed sig kind fields lim run (fun _ => num)
      exact ⟨_,_,_,.base tree,small⟩
  | group body sp _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,child,ty,size⟩ := Copy.group_input run
      obtain ⟨_,_,_,tree,small⟩ := ih (by omega) child (ty.symm.trans num)
      exact ⟨_,_,_,.group body sp tree,by omega⟩
  | @arith l r op sp arith _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,_,_,ok,size,both⟩ := sizes_of run
      obtain ⟨i,j,_⟩ := ints arith ok
      obtain ⟨left,right⟩ := both i j
      obtain ⟨_,_,_,a,p⟩ := il (by omega) left i
      obtain ⟨_,_,_,b,q⟩ := ir (by omega) right j
      cases chain : leftChain op l with
      | false => exact ⟨_,_,_,.pair sp arith chain a b,by simp [size,node]; omega⟩
      | true => exact ⟨_,_,_,.more sp arith chain a b,by simp [size,node]; omega⟩

theorem Body.result (body : Body s h ns ss e) {env m action want sizes t}
    (run : scanAt 16 s m env action want sizes ss e = some t) : t.ty = .bool := by
  induction body generalizing env sizes with
  | old prior => exact prior.result run
  | step b _ _ ih =>
    obtain ⟨_,_,rest⟩ := scanAt_step b run
    exact ih rest
  | compare _ cmp _ _ =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨i,last,rfl⟩ := run
    obtain ⟨i,_,_,_,_,_,ok⟩ := LocalTail.split last
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
    rcases cmp with rfl | ⟨rfl,_⟩ <;> cases il : i.ty <;> rw [il] at ret <;>
      first | contradiction | exact (Option.some.inj ret).symm

theorem Body.derive (body : Body s h ns ss e) {sizes want t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : scanAt 16 s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t) :
    ∃ w n, Checked s h ns ss e w n ∧
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  induction body generalizing sizes with
  | old prior =>
    obtain ⟨_,_,ok,small⟩ := prior.derive placed sig kind fields run
    exact ⟨_,_,.old ok,small⟩
  | step b value _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨num,_,_,ok,small⟩ := value.derive placed sig kind fields (d := 16) (by decide) init
      (fun need => need.integer (by simp) rest False.elim)
    rw [num] at rest
    obtain ⟨_,_,tail,bound⟩ := ih rest
    exact ⟨_,_,.step b ok tail,charge small bound⟩
  | compare sp cmp left right =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    obtain ⟨i,j,_,_,l,r,ok,size,both⟩ := sizes_of last
    have same := agree ok
    have lhs : i.ty = .int := by
      rcases cmp with rfl | ⟨_,fixed⟩
      · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
        cases il : i.ty <;> rw [il] at ret <;> first | rfl | contradiction
      · rcases fixed with a | b
        · exact a.integer placed sig kind fields (d := 15) (by decide) l
        · exact same.mpr (b.integer placed sig kind fields (d := 15) (by decide) r)
    obtain ⟨leftRun,rightRun⟩ := both lhs (same.mp lhs)
    obtain ⟨_,_,_,a,small⟩ := left.derive placed sig kind fields (d := 15) (by decide) leftRun lhs
    obtain ⟨_,_,_,b,bound⟩ := right.derive placed sig kind fields (d := 15) (by decide)
      rightRun (same.mp lhs)
    exact ⟨_,_,.done (.compare sp (cmp.imp_right And.left) a b),by simp [size,node]; omega⟩

theorem Body.entry (body : Body s h [] ss e) (shape : h.2.body = .mk ss e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    h.2.kind = .fn ∧ ∀ label, s.fields = [(label,.int)] →
      ∃ w n, Checked s h [] ss e w n ∧ (Budget s h → n ≤ 272) := by
  obtain ⟨t,run,ty⟩ := input
  have lim := fun lim : Budget s h => lim t run
  rw [shape] at run
  change scanAt 16 s h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) [] ss e = some t at run
  have bool := body.result run
  have kind : h.2.kind = .fn := by
    simp only [bool,resultSort] at ty
    cases k : h.2.kind <;> simp [k] at ty ⊢ <;> contradiction
  refine ⟨kind,fun _ fields => ?_⟩
  rw [kind] at run
  obtain ⟨_,_,ok,bound⟩ := body.derive placed sig kind fields run
  exact ⟨_,_,ok,fun b => by have := lim b; omega⟩

end Pipeline.Surface.Tr.Fragment.Wrapped
