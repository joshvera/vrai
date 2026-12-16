import Pipeline.Surface.Tr.RecordChoice.Build
import Pipeline.Surface.Tr.RecordChoice.Bounds
import Pipeline.Surface.Tr.Preservation.ModelAssembly

/-! Experimental #248. Derive all three selected bodies from their
recorded declarations. The entry budgets are the translator's actual ones. -/
namespace Pipeline.Surface.Tr.RecordChoice
open _root_.Surface TypedTLA Fragment.Calls Fragment.Preservation.Extension

structure Ref where
  path : Path
  span : Span
  key : String
  fn : SFn

def Ref.expr (r : Ref) : SExpr := .mk (.path r.path) r.span
def Ref.target (r : Ref) : ResolvedFn := (r.fn,0,r.key)
def Ref.cx (r : Ref) (st : Check.St) (receiver : Bool) : Cx :=
  { st, unit := 0, fn := r.fn.name.text, key := r.key, stack := [r.fn.name.text],
    self := if receiver then some "self" else none }

structure Found (st : Check.St) (r : Ref) : Prop where
  lookup : st.resAt.get? (0,r.path.span.lo,r.path.span.hi) = some (.fn r.key)
  decl : st.fnDefs.get? r.key = some (r.fn,0)

variable {p : Pair} {st : Check.St} {r : Ref}

theorem Found.ref (h : Found st r) : refFn st r.expr = .ok r.target := by
  simp only [refFn,Ref.expr,refPath,Bind.bind,Except.bind,pure,Except.pure,pathKey,h.lookup,h.decl]
  rfl

inductive Initializer (p : Pair) (cx : Cx) : SBlock → Initial S → Prop where
  | record {e t} (s : Span) (first : Arm p cx Closed 999 e t) :
      Initializer p cx (.mk [] e s) t

inductive Successor (p : Pair) (cx : Cx) : SBlock → List (Step S) → Prop where
  | choice {es ts} (s block : Span) (steps : Arms p cx Γ 997 es ts) :
      Successor p cx (.mk [] (.mk (.any [] (.arms es)) s) block) ts

inductive Invariant (p : Pair) (cx : Cx) : SBlock → Pred S → Prop where
  | different {l r a b s} (outer : Span) (plain : Plain cx s)
      (left : Num p cx Γ 996 l a) (right : Num p cx Γ 995 r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      Invariant p cx (.mk [] (.mk (.binary .ne l r) s) outer) (Tm.not (Tm.eq a b))

def initial (p : Pair) (cx : Cx) : (b : SBlock) → Option { t // Initializer p cx b t }
  | .mk [] e s => do
    let t ← record p cx Closed 999 e
    return ⟨_,.record s t.property⟩
  | _ => none

def successor (p : Pair) (cx : Cx) : (b : SBlock) → Option { ts // Successor p cx b ts }
  | .mk [] (.mk (.any [] (.arms es)) s) block => do
    let ts ← build p cx Γ 997 es
    return ⟨_,.choice s block ts.property⟩
  | _ => none

def invariant (p : Pair) (cx : Cx) : (b : SBlock) → Option { t // Invariant p cx b t }
  | .mk [] (.mk (.binary .ne l r) s) outer => do
    let pl ← plain cx s
    let a ← number p cx Γ 12 996 l
    let b ← number p cx Γ 12 995 r
    let lhs ← scalar cx l.sp
    let rhs ← scalar cx r.sp
    return ⟨_,.different outer pl.down a.property b.property lhs.down rhs.down⟩
  | _ => none

theorem Initializer.sound {t} (layout : Layout p st)
    (h : Initializer p (r.cx st false) r.fn.body t) :
    stepActOf st S r.target Closed false = .ok t := by
  generalize body : r.fn.body = block at h
  cases h with
  | record _ first =>
    simp only [stepActOf,stepIn,Ref.target,Bool.false_eq_true,↓reduceIte,
      pure,Except.pure,Bind.bind,Except.bind,body]
    rw [trBlockA.eq_def]
    exact first.sound layout

def Receiver (r : Ref) := ∃ s, r.fn.selfParam = some ⟨.move,s⟩ ∧ r.fn.params = []

theorem Receiver.bound (h : Receiver r) (no : st.effects = []) :
    (r.cx st false).checkedState r.fn = .ok (r.cx st true) := by
  obtain ⟨_,recv,params⟩ := h
  simp only [Cx.checkedState,Ref.cx,no,Cx.bindState,recv,params]
  rfl

theorem Successor.sound {ts} (layout : Layout p st) (no : st.effects = []) (self : Receiver r)
    (h : Successor p (r.cx st true) r.fn.body ts) :
    stepActOf st S r.target Γ true = .ok (Ta.any ts) := by
  generalize body : r.fn.body = block at h
  cases h with
  | choice s _ steps =>
    have bound := self.bound no
    simp only [stepActOf,stepIn,Ref.target,↓reduceIte,body]
    erw [bound]
    simp only [Bind.bind,Except.bind]
    rw [trBlockA.eq_def]
    exact choices layout s steps

private theorem translateNe {cx : Cx} {k l r a b s} (layout : Layout p cx.st)
    (plain : Plain cx s) (left : Num p cx Γ (k+1) l a) (right : Num p cx Γ k r b)
    (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
    trBlockAt (k+5) .empty Γ cx .bool [] (.mk (.binary .ne l r) s) = .ok (Tm.not (Tm.eq a b)) := by
  rw [trBlockAt,trBlock]
  have x := left.sound layout
  have y := integerAt (right.sound layout)
  simp only [tr,plain,trBinary,lhs,rhs,x,y,Bind.bind,Except.bind]
  rfl

theorem Invariant.sound {t} (layout : Layout p st) (no : st.effects = [])
    (found : Found st r) (self : Receiver r)
    (h : Invariant p (r.cx st true) r.fn.body t) :
    statePred st S r.expr = .ok t := by
  generalize body : r.fn.body = block at h
  have bound := self.bound no
  obtain ⟨_,recv,params⟩ := self
  cases h with
  | different outer plain left right lhs rhs =>
    simp only [statePred,statePredIn,found.ref,Bind.bind,Except.bind,statePredFn,Ref.target,
      recv,params,body]
    erw [bound]
    simp only [Bind.bind,Except.bind]
    have hit := translateNe (k := 995) (cx := r.cx st true) layout plain left right lhs rhs
    erw [hit]
    rfl

end Pipeline.Surface.Tr.RecordChoice
