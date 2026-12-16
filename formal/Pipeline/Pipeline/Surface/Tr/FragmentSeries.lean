import Pipeline.Surface.Tr.FragmentDualTailTr

/-! # Experimental F0019 / #248, syntax and cost for scoped integer sequences -/

namespace Pipeline.Surface.Tr.Fragment.Series
open _root_.Surface Mixed LocalTail Sequential
open DualTail (Context push)

/-- Compute both visits and the longest charged path. The flattened
visit only matters at a same-operator left child. -/
structure Info where
  marks : Writes
  flat : Writes
  height : Nat

def atom (w : Writes) : Info := ⟨w,⟨[],[]⟩,1⟩
def enclose (sp : Span) (a : Info) : Info := ⟨a.marks.mark sp .number,⟨[],[]⟩,a.height+1⟩
def cons (a b : Info) : Info :=
  ⟨a.marks.thenWrite b.marks,⟨[],[]⟩,max a.height b.height+1⟩

abbrev Parse := Context → SExpr → Option Info

/-- An initializer uses the old environment. Only the suffix sees the
new binder. The expression depth stays constant throughout this loop. -/
def walk (init exit : Parse) (ρ : Context) : List SStmt → SExpr → Option Info
  | [], e => exit ρ e
  | st :: ss, e =>
    match st with
    | .let_ (.mk (.path ⟨[x],_⟩) _) none a _ => do
      let u ← init ρ a
      let v ← walk init exit (push ρ x.text .num) ss e
      return cons u v
    | _ => none

def combine (d : Nat) (op : _root_.Surface.BinaryOp) (sp : Span) (l r : SExpr) (a b : Info) : Info :=
  let chain := a.flat.thenWrite b.marks
  let u := if leftChain op l then chain else Wrapped.order d l r a.marks b.marks
  let v := if leftChain op l then chain else Wrapped.start d op l r a.marks b.marks
  ⟨u.mark sp .number,v,max a.height b.height+1⟩

def number : Nat → Parse
  | 0 => fun _ _ => none
  | d+1 => fun ρ e => match e with
    | .mk (.int _) sp => some (atom ⟨[(sp,.number)],[]⟩)
    | .mk (.unary .neg (.mk (.int _) p)) sp => some (atom ⟨[(sp,.number),(p,.number)],[]⟩)
    | .mk (.path ⟨[x],p⟩) sp =>
      if x.text ∈ ρ .num then some (atom ⟨[(sp,.number)],[(p,x.text)]⟩) else none
    | .mk (.block (.mk ss e _)) sp => (walk (number d) (number d) ρ ss e).map (enclose sp)
    | .mk (.binary .add l r) sp => do
      return combine d .add sp l r (← number d ρ l) (← number d ρ r)
    | .mk (.binary .sub l r) sp => do
      return combine d .sub sp l r (← number d ρ l) (← number d ρ r)
    | _ => none

variable {s : Schema} {h : Header} {d : Nat} {ρ : Context} {e : SExpr}
  {ss : List SStmt} {a : Info}

/-- A source size bound at any successful independent inference,
including expected-type positions. No checker state is an input. -/
def FitsSize (e : SExpr) (a : Info) :=
  ∀ {s m depth env want t}, expr s m depth env false want e = some t → a.height ≤ t.size.nodes

structure Operand (d : Nat) (ρ : Context) (e : SExpr) (a : Info) : Prop where
  trace : ∀ {s h}, Grouped.Trace s h .operand (ρ .num) d e a.marks a.flat a.height
  size : FitsSize e a

abbrev Tail := Context → SExpr → Info → Prop

inductive Spine (d : Nat) (last : Tail) : Context → List SStmt → SExpr → Info → Prop where
  | done {ρ : Context} {e : SExpr} {a : Info} (ok : last ρ e a) : Spine d last ρ [] e a
  | step (b : Sequential.Binding) {ρ : Context} {ss : List SStmt} {e : SExpr} {u v : Info} (ok : Operand d ρ b.value u)
      (more : Spine d last (push ρ b.binder.text .num) ss e v) :
      Spine d last ρ (b.stmt :: ss) e (cons u v)

/-- Shared by inner operands and the numeric prefix of a Boolean guard. -/
theorem walk_sound {init exit : Parse} {last : Tail}
    (head : ∀ {ρ e a}, init ρ e = some a → Operand d ρ e a)
    (endAt : ∀ {ρ e a}, exit ρ e = some a → last ρ e a)
    (run : walk init exit ρ ss e = some a) : Spine d last ρ ss e a := by
  induction ss generalizing ρ a with
  | nil => exact .done (endAt run)
  | cons st ss ih =>
    simp only [walk] at run
    split at run
    · rename_i x path pat value stmt
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,l,_,r,rfl⟩ := run
      exact .step ⟨x,path,pat,value,stmt⟩ (head l) (ih r)
    · contradiction

theorem Spine.size {last : Tail} (ok : Spine d last ρ ss e a)
    (terminal : ∀ {ρ e a}, last ρ e a → FitsSize e a)
    {m depth env want t sizes} (run : scanAt depth s m env false want sizes ss e = some t) :
    a.height + (sizes.map (·.nodes)).sum ≤ t.size.nodes := by
  induction ok generalizing env sizes with
  | done tail =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,val,rfl⟩ := run
    have bound := terminal tail val
    simp [node]; omega
  | step b op _ ih =>
    obtain ⟨_,val,rest⟩ := scanAt_step b run
    have left := op.size val
    have right := ih rest
    simp [node,leaf] at right
    simp only [cons]
    omega

theorem Spine.trace (ok : Spine d (Operand d) ρ ss e a) :
    Grouped.Trace s h (.steps ss) (ρ .num) d e a.marks ⟨[],[]⟩ a.height := by
  induction ok with
  | done tail => exact .last (.take tail.trace)
  | step b op _ ih => exact .step b (.take op.trace) ih

theorem Operand.block {body sp} (ok : Spine d (Operand d) ρ ss e a) :
    Operand (d+1) ρ (.mk (.block (.mk ss e body)) sp) (enclose sp a) := by
  constructor
  · intro s h
    cases ok with
    | done tail => exact .group body sp tail.trace
    | step b op more => exact .block body sp (Spine.step b op more).trace
  · intro s m depth env want t run
    cases depth with
    | zero => contradiction
    | succ depth =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,scan,rfl⟩ := run
      have len := ok.size (fun t => t.size) (s := s) (m := m) (depth := depth)
        (env := env) (want := want) (sizes := []) scan
      simp [enclose,node] at len ⊢
      omega

theorem Operand.pair {op : _root_.Surface.BinaryOp} {l r u v} (sp : Span)
    (kind : op = .add ∨ op = .sub) (left : Operand d ρ l u) (right : Operand d ρ r v) :
    Operand (d+1) ρ (.mk (.binary op l r) sp) (combine d op sp l r u v) := by
  constructor
  · intro s h
    cases same : leftChain op l <;> simp only [combine,same,Bool.false_eq_true,↓reduceIte]
    · exact .pair sp kind same left.trace right.trace
    · exact .more sp kind same left.trace right.trace
  · intro s m depth env want t run
    cases depth with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,a,b,_,size,_⟩ := Operands.sizes_of run
      have i := left.size a
      have j := right.size b
      simp [combine,size,node]; omega

theorem number_sound (run : number d ρ e = some a) : Operand d ρ e a := by
  induction d generalizing ρ e a with
  | zero => contradiction
  | succ d ih =>
    rw [number] at run
    dsimp only at run
    split at run
    · cases run
      refine ⟨.base (Fusion.Side.number (ρ := ρ) (d := d) (.lit _ _)).trace,?_⟩
      intro s m depth env want t val
      cases depth with
      | zero => contradiction
      | succ =>
        rw [expr] at val
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
        obtain ⟨_,_,rfl⟩ := val
        simp [node,leaf,atom]
    · cases run
      refine ⟨.base (Fusion.Side.number (ρ := ρ) (d := d) (.negative _ _ _)).trace,?_⟩
      intro s m depth env want t val
      cases depth with
      | zero => contradiction
      | succ =>
        rw [expr] at val
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
        obtain ⟨_,_,rfl⟩ := val
        simp [node,leaf,atom]
    · rename_i x p sp
      split at run <;> try contradiction
      rename_i hit
      cases run
      refine ⟨.base (Fusion.Side.number (ρ := ρ) (d := d) (.use ⟨x,p,sp⟩ hit)).trace,?_⟩
      intro s m depth env want t val
      cases depth with
      | zero => contradiction
      | succ =>
        rw [expr] at val
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
        obtain ⟨_,_,rfl⟩ := val
        simp [node,leaf,atom]
    · obtain ⟨_,sub,rfl⟩ := Option.map_eq_some_iff.mp run
      exact Operand.block (walk_sound ih ih sub)
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,l,_,r,rfl⟩ := run
      exact Operand.pair _ (.inl rfl) (ih l) (ih r)
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,l,_,r,rfl⟩ := run
      exact Operand.pair _ (.inr rfl) (ih l) (ih r)
    · contradiction

end Pipeline.Surface.Tr.Fragment.Series
