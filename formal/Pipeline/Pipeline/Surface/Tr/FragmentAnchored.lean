import Pipeline.Surface.Tr.FragmentGroupedRun

/-! # Experimental F0019 / #248, integer anchors across statement scopes -/

namespace Pipeline.Surface.Tr.Fragment.Anchored
open _root_.Surface Mixed LocalTail Sequential
open Operands (sizes_of charge)
open Stack (Need)
open Grouped (Form Checked)

/-- An anchor fixes the result even when equality selected an arbitrary
expectation. Each initializer is inferred before its binder is installed.
Demand from the suffix must be independent of the eventual result type. -/
inductive Fixed (s : Schema) (h : Header) : Option (List SStmt) → List String → SExpr → Prop where
  | old {ns e} (fixed : Wrapped.Fixed ns e) : Fixed s h none ns e
  | block {ns ss e} (body sp) (inner : Fixed s h (some ss) ns e) :
      Fixed s h none ns (.mk (.block (.mk ss e body)) sp)
  | tail {ns e} (inner : Fixed s h none ns e) : Fixed s h (some []) ns e
  | step (b : Sequential.Binding) {ns ss e}
      (init : Form s h .value ns (Need False b.binder.text ss e) b.value)
      (rest : Fixed s h (some ss) (b.binder.text :: ns) e) :
      Fixed s h (some (b.stmt :: ss)) ns e

section
variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e : SExpr}

theorem Fixed.integer {k} (fixed : Fixed s h k ns e) {label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) :
    Many.Cases k (∀ {d want t}, d ≤ 16 →
      expr s h.1.isSome d (Sequential.locals h ns) false want e = some t → t.ty = .int)
    (fun ss => ∀ {d want sizes t}, d ≤ 16 →
      scanAt d s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t →
      t.ty = .int) := by
  induction fixed with
  | old prior => exact fun lim run => prior.integer placed sig kind fields lim run
  | block body sp _ ih =>
    intro d want t lim run
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨child,inside,rfl⟩ := run
      exact ih (d := d) (t := child) (sizes := []) (by omega) inside
  | tail _ ih =>
    intro d want sizes t lim run
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨child,tail,rfl⟩ := run
    exact ih (t := child) lim tail
  | step b value _ ih =>
    intro d want sizes t lim run
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨num,_⟩ := value.derive placed sig kind fields lim init
      (fun need => need.integer (by simp) rest False.elim)
    rw [num] at rest
    exact ih lim rest

/-- Use the successful source runs in their original contexts. Only after
this step may the two operands be re-read without expectations. -/
theorem equality {l r label d wl wr i j t}
    (fixed : Fixed s h none ns l ∨ Fixed s h none ns r)
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (left : expr s h.1.isSome d (Sequential.locals h ns) false wl l = some i)
    (right : expr s h.1.isSome d (Sequential.locals h ns) false wr r = some j)
    (ok : binary .eq i.ty j.ty = some t) : i.ty = .int ∧ j.ty = .int := by
  rcases fixed with a | b
  · have num := a.integer placed sig kind fields lim left
    exact ⟨num,(agree ok).mp num⟩
  · have num := b.integer placed sig kind fields lim right
    exact ⟨(agree ok).mpr num,num⟩

end

inductive Body (s : Schema) (h : Header) : List String → List SStmt → SExpr → Prop where
  | old {ns ss e} (body : Grouped.Body s h ns ss e) : Body s h ns ss e
  | step (b : Sequential.Binding) {ns ss e}
      (init : Form s h .value ns (Need False b.binder.text ss e) b.value)
      (rest : Body s h (b.binder.text :: ns) ss e) : Body s h ns (b.stmt :: ss) e
  | eq {ns l r} (sp : Span) (fixed : Fixed s h none ns l ∨ Fixed s h none ns r)
      (left : Form s h .operand ns True l) (right : Form s h .operand ns True r) :
      Body s h ns [] (.mk (.binary .eq l r) sp)

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e : SExpr}

theorem Body.result (body : Body s h ns ss e) {env m action want sizes t}
    (run : scanAt 16 s m env action want sizes ss e = some t) : t.ty = .bool := by
  induction body generalizing env sizes with
  | old prior => exact prior.result run
  | step b _ _ ih =>
    obtain ⟨_,_,rest⟩ := scanAt_step b run
    exact ih rest
  | eq _ _ _ _ =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨i,last,rfl⟩ := run
    obtain ⟨i,_,_,_,_,_,ok⟩ := LocalTail.split last
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
    cases il : i.ty <;> rw [il] at ret <;>
      first | contradiction | exact (Option.some.inj ret).symm

theorem Body.derive (body : Body s h ns ss e) {sizes want t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : scanAt 16 s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t) :
    ∃ w n, Checked s h ns ss e w n ∧
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  induction body generalizing sizes with
  | old prior => exact prior.derive placed sig kind fields run
  | step b value _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨num,_,_,ok,small⟩ := value.derive placed sig kind fields (d := 16) (by decide) init
      (fun need => need.integer (by simp) rest False.elim)
    rw [num] at rest
    obtain ⟨_,_,tail,bound⟩ := ih rest
    exact ⟨_,_,.step b ok tail,charge small bound⟩
  | eq sp fixed left right =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    obtain ⟨i,j,_,_,l,r,ok,size,both⟩ := sizes_of last
    obtain ⟨lhs,rhs⟩ := equality fixed placed sig kind fields (by decide) l r ok
    obtain ⟨leftRun,rightRun⟩ := both lhs rhs
    obtain ⟨_,_,_,_,a,small⟩ := left.derive placed sig kind fields (d := 15) (by decide) leftRun (fun _ => lhs)
    obtain ⟨_,_,_,_,b,bound⟩ := right.derive placed sig kind fields (d := 15) (by decide)
      rightRun (fun _ => rhs)
    exact ⟨_,_,.done (.compare sp (.inr rfl) a b),by simp [size,node]; omega⟩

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

end Pipeline.Surface.Tr.Fragment.Anchored
