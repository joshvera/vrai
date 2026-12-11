import Pipeline.SymEval

/-!
# The initial states, by `init`'s choices (F0017 M2b, S3c)

`ShallowCert` asks that `init` does not err and that each initial state is some `enc x` that
holds `C` and `I`. Listing the initial states proves this at a cost that grows with their
number, which is the product of the sizes of `init`'s choices: `N · 4^N` for ewd998 at `N`
nodes. Here the proof follows `init`'s action instead. `AllOk Q r` says that the answer `r`
does not err and that each state in it holds `Q`; there is one lemma for each constructor of
an action. At a choice `oneOf x d a`, the domain `d` is evaluated (it does not read the earlier
choices, so the kernel evaluates it with them free), and the body is proved once for a value
of the domain's *shape*: a value whose Booleans, tags and integers are variables
(`shape`). The cost is then the sum of the domains' sizes, not their product.

`Val.fst?` and the other readers below make `dec`, which a generated shallow model uses to
name the state an initial value encodes; `enc (dec v) = v` is then checked by evaluation.
-/

namespace Pipeline.Shallow

open TypedTLA Pipeline.SymEval

/-- The answer `r` of an action does not err and each of its states holds `Q`. -/
def AllOk (Q : Val → Prop) (r : List Val × Bool) : Prop := r.2 = false ∧ ∀ s ∈ r.1, Q s

section

variable {c : Cfg} {ρ : ValEnv} {Q : Val → Prop}

theorem allOk_ret {e : Expr} {s : Val} (h : evalM c .empty ρ e = .ok s) (q : Q s) :
    AllOk Q (evalActionM c ρ (.ret e)) := by
  rw [evalActionM_ret, h]
  exact ⟨rfl, fun s' hs => by simp at hs; exact hs ▸ q⟩

theorem allOk_letAct {x : Var} {e : Expr} {a : Action} {v : Val}
    (h : evalM c .empty ρ e = .ok v) (k : AllOk Q (evalActionM c (ρ.extend x v) a)) :
    AllOk Q (evalActionM c ρ (.letAct x e a)) := by
  rw [evalActionM_letAct, h]; exact k

theorem allOk_oneOfList {f : Val → List Val × Bool} :
    ∀ {xs : List Val}, (∀ v ∈ xs, AllOk Q (f v)) → AllOk Q (evalAction.evalOneOfList f xs)
  | [], _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | v :: vs, k => by
    rw [evalOneOfList_cons]
    have hv := k v List.mem_cons_self
    have hvs := allOk_oneOfList fun w hw => k w (List.mem_cons_of_mem _ hw)
    refine ⟨by simp [hv.1, hvs.1], fun s hs => ?_⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact hv.2 s hs
    · exact hvs.2 s hs

/-- A choice: each value of the domain. -/
theorem allOk_oneOf {x : Var} {d : Expr} {a : Action} {xs : List Val}
    (h : evalM c .empty ρ d = .ok (.set xs))
    (k : ∀ v ∈ xs, AllOk Q (evalActionM c (ρ.extend x v) a)) :
    AllOk Q (evalActionM c ρ (.oneOf x d a)) := by
  rw [evalActionM_oneOf, h]
  exact allOk_oneOfList fun v hv => k v (mem_sortVals.1 hv)

/-- Whether `d` evaluates to a set of values of one shape: each is `shape (proj v)`. -/
def shapeOk {β : Type} (c : Cfg) (ρ : ValEnv) (d : Expr) (shape : β → Val) (proj : Val → β) :
    Bool :=
  match evalM c .empty ρ d with
  | .ok (.set xs) => xs.all fun v => decide (v = shape (proj v))
  | _ => false

/-- A choice over values of one shape: the body proved once, for the shape's variables. The
kernel decides `shapeOk` by evaluating the domain, also where earlier choices are variables
that the domain does not read. -/
theorem allOk_oneOf_shape {β : Type} {x : Var} {d : Expr} {a : Action} (shape : β → Val)
    (proj : Val → β) (h : shapeOk c ρ d shape proj = true)
    (k : ∀ b, AllOk Q (evalActionM c (ρ.extend x (shape b)) a)) :
    AllOk Q (evalActionM c ρ (.oneOf x d a)) := by
  unfold shapeOk at h
  split at h
  · rename_i xs hd
    refine allOk_oneOf hd fun v hv => ?_
    have := List.all_eq_true.1 h v hv
    rw [of_decide_eq_true this]; exact k _
  · exact absurd h (by simp)

/-- The last step: `e` evaluates to a state that holds `Q`. -/
theorem allOk_ret_of {e : Expr}
    (h : match evalM c .empty ρ e with | .ok s => Q s | .err => False) :
    AllOk Q (evalActionM c ρ (.ret e)) := by
  split at h
  · rename_i s hs; exact allOk_ret hs h
  · exact h.elim

/-- An encoded state, named by reading it off: `dec`. -/
theorem exists_dec {St : Type} {enc : St → Val} {P : St → Prop} (dec : Val → St) {s : Val}
    (h : s = enc (dec s)) (q : P (dec s)) : ∃ x, s = enc x ∧ P x := ⟨dec s, h, q⟩

theorem allOk_req {e : Expr} {a : Action} {b : Bool} (h : evalM c .empty ρ e = .ok (.bool b))
    (k : b = true → AllOk Q (evalActionM c ρ a)) : AllOk Q (evalActionM c ρ (.req e a)) := by
  rw [evalActionM_req, h]
  cases b
  · exact ⟨rfl, fun _ h => absurd h (by simp)⟩
  · simpa using k rfl

theorem allOk_any : ∀ {bs : List Action}, (∀ a ∈ bs, AllOk Q (evalActionM c ρ a)) →
    AllOk Q (evalActionM c ρ (.any bs))
  | [], _ => by rw [evalActionM_any, evalActionsM_nil]; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | b :: bs, k => by
    rw [evalActionM_any, evalActionsM_cons]
    have hb := k b List.mem_cons_self
    have hbs : AllOk Q (evalActionM c ρ (.any bs)) :=
      allOk_any fun a ha => k a (List.mem_cons_of_mem _ ha)
    rw [evalActionM_any] at hbs
    refine ⟨by simp [hb.1, hbs.1], fun s hs => ?_⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact hb.2 s hs
    · exact hbs.2 s hs

end

/-! ### Reading a state's fields off a value -/

namespace Val

def fst? : Val → Option Val
  | .pair a _ => some a
  | _ => none

def snd? : Val → Option Val
  | .pair _ b => some b
  | _ => none

/-- The value of a map's `i`-th entry. -/
def entry? (i : Nat) : Val → Option Val
  | .map es => (es[i]?).map (·.2)
  | _ => none

def left? : Val → Option Val
  | .inl a => some a
  | _ => none

def right? : Val → Option Val
  | .inr a => some a
  | _ => none

/-- A sum's tag: `true` for `inr`. -/
def tag? : Val → Option Bool
  | .inl _ => some false
  | .inr _ => some true
  | _ => none

/-- The tag of a sum laid out by a Boolean field. -/
theorem tag?_ite (b : Bool) (l r : Val) : tag? (if b = true then .inr r else .inl l) = some b := by
  cases b <;> rfl

def int? : Val → Option Int
  | .int n => some n
  | _ => none

def bool? : Val → Option Bool
  | .bool b => some b
  | _ => none

end Val

end Pipeline.Shallow
