import Raw

namespace F0029.Raw
open Surface Slice

-- An all-empty subtree can acquire its type from the remaining arms.
def needs : Expr → Bool
  | .mk (.seq []) _ => true
  | .mk (.block (.mk [] a _)) _ => needs a
  | .mk (.if_ _ (.mk [] a _) (some b)) _ => needs a && needs b
  | _ => false

def delayed (w : Option Ty) (a : Expr) : Bool := w.isNone && needs a

/-- Keep the actual check order even when the first source arm was deferred.
The equality witnessing why that order was legal erases. -/
inductive Order (w : Option Ty) (a : Expr) (u v : Ty) :
    Option Ty → Option Ty → Type where
  | first : delayed w a = false → Order w a u v w (sibling w u)
  | later : delayed w a = true → Order w a u v (sibling w v) w

/-- Each child belongs to this exact raw occurrence and its own scope.
Separate constructors retain the conversion and the heterogeneous joins.
Neither source interpretations nor final recording tables are inputs. -/
inductive Checked : Env → Option Ty → Expr → Ty → Type where
  | int (z : Int) : Fits (.scalar .int) w → Checked Γ w (.mk (.int z) s) (.scalar .int)
  | nat (z : Int) : 0 ≤ z → Checked Γ (some (.scalar .nat)) (.mk (.int z) s) (.scalar .nat)
  | neg (z : Int) : Fits (.scalar .int) w → 0 ≤ z → z < 2^63 →
      Checked Γ w (.mk (.unary .neg (.mk (.int z) p)) s) (.scalar .int)
  | negZero : Checked Γ (some (.scalar .nat)) (.mk (.unary .neg (.mk (.int 0) p)) s)
      (.scalar .nat)
  | bool (b : Bool) : Fits (.scalar .bool) w → Checked Γ w (.mk (.bool b) s) (.scalar .bool)
  | localVar (x : Ident) (k : Scalar) : Γ x.text = some k → Fits (.scalar k) w →
      Checked Γ w (path x p s) (.scalar k)
  | narrow (x : Ident) : Γ x.text = some .int →
      Checked Γ (some (.scalar .nat)) (path x p s) (.scalar .nat)
  | nil : Checked Γ (some .seqInt) (.mk (.seq []) s) .seqInt
  | one (z : Int) : Fits .seqInt w → Checked Γ w (.mk (.seq [.mk (.int z) p]) s) .seqInt
  | block : Checked Γ w a t → Checked Γ w (.mk (.block (.mk [] a p)) s) t
  | bind (x : Ident) : Checked Γ none a (.scalar k) → Checked (put Γ x.text k) w b t →
      Checked Γ w (binding x p q r a b u s) t
  | same : Checked Γ (some (.scalar .bool)) g (.scalar .bool) →
      Checked Γ wa a t → Checked Γ wb b t → Order w a t t wa wb →
      Checked Γ w (branch g a b p s) t
  | left : Checked Γ (some (.scalar .bool)) g (.scalar .bool) →
      Checked Γ wa a (.scalar .nat) → Checked Γ wb b (.scalar .int) →
      Order w a (.scalar .nat) (.scalar .int) wa wb →
      Checked Γ w (branch g a b p s) (.scalar .int)
  | right : Checked Γ (some (.scalar .bool)) g (.scalar .bool) →
      Checked Γ wa a (.scalar .int) → Checked Γ wb b (.scalar .nat) →
      Order w a (.scalar .int) (.scalar .nat) wa wb →
      Checked Γ w (branch g a b p s) (.scalar .int)

/-- No comparisons with a reconstructed source, even on the lowering path. -/
def Checked.plan : Checked Γ w e t → Plan t.shape
  | .int z _ | .nat z _ => .num z
  | .neg z _ _ _ => .num (-z)
  | .negZero => .narrow (.num 0)
  | .bool b _ => .flag b
  | .localVar x k _ _ => .read x.text k.kind
  | .narrow x _ => .narrow (.read x.text .int)
  | .nil => .nil
  | .one z _ => .one (.num z)
  | .block a => a.plan
  | .bind x a b => .bind x.text a.plan b.plan
  | .same g a b _ | .left g a b _ | .right g a b _ => .branch g.plan a.plan b.plan

abbrev Result (Γ : Env) (w : Option Ty) (e : Expr) := Option (Σ t, Checked Γ w e t)

def combine (p s : Span) (c : Checked Γ (some (.scalar .bool)) g (.scalar .bool))
    (l : Checked Γ wa a u) (r : Checked Γ wb b v) (order : Order w a u v wa wb) :
    Result Γ w (branch g a b p s) :=
  if h : u = v then
    some ⟨u, .same c l (h.symm ▸ r) (h.symm ▸ order)⟩
  else
    match u, v, l, r, order with
    | .scalar .nat, .scalar .int, x, y, o => some ⟨_, .left c x y o⟩
    | .scalar .int, .scalar .nat, x, y, o => some ⟨_, .right c x y o⟩
    | _, _, _, _, _ => none

def arms (w : Option Ty) (a b : Expr) (p s : Span)
    (c : Checked Γ (some (.scalar .bool)) g (.scalar .bool))
    (go : (hint : Option Ty) → (e : Expr) → Result Γ hint e) :
    Result Γ w (branch g a b p s) := do
  match h : delayed w a with
  | false =>
    let ⟨u, l⟩ ← go w a
    let ⟨_, r⟩ ← go (sibling w u) b
    combine p s c l r (.first h)
  | true =>
    let ⟨v, r⟩ ← go w b
    let ⟨_, l⟩ ← go (sibling w v) a
    combine p s c l r (.later h)

def lookup (Γ : Env) (w : Option Ty) (x : Ident) (p s : Span) :
    Result Γ w (path x p s) :=
  match h : Γ x.text with
  | none => none
  | some k =>
    if ok : Fits (.scalar k) w then some ⟨_, .localVar x k h ok⟩
    else if hn : k = .int ∧ w = some (.scalar .nat) then
      some ⟨_, hn.2.symm ▸ Checked.narrow x (h.trans (congrArg some hn.1))⟩
    else none

abbrev Checker := (Γ : Env) → (w : Option Ty) → (e : Expr) → Result Γ w e

def step (go : Checker) (Γ : Env) (w : Option Ty) (e : Expr) : Result Γ w e :=
  match e with
  | .mk (.int z) _ =>
    if ok : Fits (.scalar .int) w then some ⟨_, .int z ok⟩
    else if hn : w = some (.scalar .nat) ∧ 0 ≤ z then
      some ⟨_, hn.1.symm ▸ Checked.nat z hn.2⟩
    else none
  | .mk (.unary .neg (.mk (.int z) _)) _ =>
    if ok : Fits (.scalar .int) w ∧ 0 ≤ z ∧ z < 2^63 then some ⟨_, .neg z ok.1 ok.2.1 ok.2.2⟩
    else if hn : w = some (.scalar .nat) ∧ z = 0 then
      some ⟨_, hn.1.symm ▸ hn.2.symm ▸ Checked.negZero⟩
    else none
  | .mk (.bool b) _ =>
    if ok : Fits (.scalar .bool) w then some ⟨_, .bool b ok⟩ else none
  | .mk (.path ⟨[x], p⟩) s => lookup Γ w x p s
  | .mk (.seq []) _ =>
    if h : w = some .seqInt then some ⟨_, h.symm ▸ Checked.nil⟩ else none
  | .mk (.seq [.mk (.int z) _]) _ =>
    if ok : Fits .seqInt w then some ⟨_, .one z ok⟩ else none
  | .mk (.block (.mk [] a _)) _ => do
    let ⟨t, l⟩ ← go Γ w a
    return ⟨t, .block l⟩
  | .mk (.block (.mk [.let_ (.mk (.path ⟨[x], _⟩) _) none a _] b _)) _ => do
    let ⟨.scalar k, l⟩ ← go Γ none a | none
    let ⟨t, r⟩ ← go (put Γ x.text k) w b
    return ⟨t, .bind x l r⟩
  | .mk (.if_ g (.mk [] a p) (some b)) s => do
    let ⟨.scalar .bool, c⟩ ← go Γ (some (.scalar .bool)) g | none
    arms w a b p s c (go Γ)
  | _ => none

/-- The depth counter bounds raw recursion. It is not a source refusal. -/
def produce : Nat → Checker
  | 0 => fun _ _ _ => none
  | n+1 => step (produce n)

def lower (c : Checked Γ w e t) : TypedTLA.Expr := c.plan.emit

/-- Depth of this checker, not the reference frontend's fuel metric.
Unsupported forms are refused at their first step. -/
def depth : Expr → Nat
  | .mk (.block (.mk [] a _)) _ => depth a + 1
  | .mk (.block (.mk [.let_ _ none a _] b _)) _ => max (depth a) (depth b) + 1
  | .mk (.if_ g (.mk [] a _) (some b)) _ => max (depth g) (max (depth a) (depth b)) + 1
  | _ => 1

def compile (Γ : Env) (w : Option Ty) (e : Expr) : Option (Ty × TypedTLA.Expr) := do
  let ⟨t, c⟩ ← produce (depth e) Γ w e
  return (t, lower c)

end F0029.Raw
