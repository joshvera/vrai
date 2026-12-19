import ModelEvidence
import TypedTLA.TypingM

namespace F0029.Machine
open TypedTLA

def Context.core (Γ : Context) : TyEnv := fun x => (Γ x).map Shape.core

theorem Context.core_extend (Γ : Context) (x : String) (t : Shape) :
    (Γ.extend x t).core = Γ.core.extend x t.core := by
  funext y
  by_cases h : y = x <;> simp [core,extend,TyEnv.extend,h]

theorem Context.core_receiver (t : Shape) :
    (Context.receiver t).core = TyEnv.extend (fun _ => none) "self" t.core :=
  Context.core_extend _ _ _

def cfg : Cfg := { ints := .checked64 }

def atoms : List Nat → Expr
  | [] => .setEmpty
  | k :: ks => .setInsert (.atomLit k) (atoms ks)

def Value.emit (n : Nat) : Value Γ e t → Expr
  | .name x _ => .var x
  | .int z => .intLit z
  | .flag b => .boolLit b
  | .inl _ a => .inl (a.emit n)
  | .inr _ a => .inr (a.emit n)
  | .negate a => .not (a.emit n)
  | .conj a b => .and (a.emit n) (b.emit n)
  | .disj a b => .or (a.emit n) (b.emit n)
  | .brand _ e | .ascribe _ e => e.emit n
  | .union a b => .setUnion (a.emit n) (b.emit n)
  | .emptySet _ => .setEmpty
  | .singleton a => .setInsert (a.emit n) .setEmpty
  | .insert a b => .setInsert (a.emit n) (b.emit n)
  | .member a b => .mem (a.emit n) (b.emit n)
  | .join a b => .pair (a.emit n) (b.emit n)
  | .left a => .fst (a.emit n)
  | .right a => .snd (a.emit n)
  | .eq a b => .eq (a.emit n) (b.emit n)
  | .implies a b => .imp (a.emit n) (b.emit n)
  | .sub a b => .sub (a.emit n) (b.emit n)
  | .range a b => .rangeSet (a.emit n) (b.emit n)
  | .add a b => .add (a.emit n) (b.emit n)
  | .index a b => .mapIdx (a.emit n) (b.emit n)
  | .update a b c => .mapUpdate (a.emit n) (b.emit n) (c.emit n)
  | .len a => .setCard (.mapDom (a.emit n))
  | .primary => atoms (List.range n)
  | .carrier _ count => atoms (List.range count)
  | .diff a b => .setDiff (a.emit n) (b.emit n)
  | .inter a b => .setInter (a.emit n) (b.emit n)
  | .card a => .setCard (a.emit n)
  | .select c a b => .ite (c.emit n) (a.emit n) (b.emit n)
  | .unbrand _ e => e.emit n
  | .casesOnSum x y e l r => .matchSum (e.emit n) x (l.emit n) y (r.emit n)
  | .bind x e b => .letIn x (e.emit n) (b.emit n)
  | .all x d b => .forallIn x (d.emit n) (b.emit n)
  | .tabulate x d b => .mapOf x (d.emit n) (b.emit n)

def Body.emit (n : Nat) : Body Γ a t → Action
  | .give s => .ret (s.emit n)
  | .require e b => .req (e.emit n) (b.emit n)
  | .call _ x a b => .letAct x (a.emit n) (b.emit n)
  | .either a b => .any [a.emit n, b.emit n]
  | .over x d b => .oneOf x (d.emit n) (b.emit n)
  | .each x b => .oneOf x (atoms (List.range n)) (b.emit n)

theorem atoms_typed : HasTypeM .empty Γ (atoms ns) (.set .atom) := by
  induction ns with
  | nil => exact .setEmpty
  | cons _ _ ih => exact .setInsert .atomLit ih

theorem Value.typed (v : Value Γ e t) : HasTypeM .empty Γ.core (v.emit n) t.core := by
  induction v with
  | name _ h => exact .var (by simp [Context.core,h])
  | int => exact .intLit
  | flag => exact .boolLit
  | inl _ _ h => exact .inl h
  | inr _ _ h => exact .inr h
  | negate _ h => exact .not h
  | conj _ _ l r => exact .and l r
  | disj _ _ l r => exact .or l r
  | brand _ _ h | ascribe _ _ h => exact h
  | union _ _ a b => exact .setUnion a b
  | emptySet => exact .setEmpty
  | singleton _ h => exact .setInsert h .setEmpty
  | insert _ _ l r => exact .setInsert l r
  | member _ _ l r => exact .mem l r
  | join _ _ l r => exact .pair l r
  | left _ h => exact .fst h
  | right _ h => exact .snd h
  | eq _ _ l r => exact .eq l r
  | implies _ _ l r => exact .imp l r
  | sub _ _ l r => exact .subOp l r
  | range _ _ l r => exact .rangeSet l r
  | add _ _ l r => exact .add l r
  | index _ _ a b => exact .mapIdx a b
  | update _ _ _ a b c => exact .mapUpdate a b c
  | len _ a => exact .setCard (.mapDom a)
  | primary => exact atoms_typed
  | carrier => exact atoms_typed
  | diff _ _ l r => exact .setDiff l r
  | inter _ _ l r => exact .setInter l r
  | card _ h => exact .setCard h
  | select _ _ _ c l r => exact .ite c l r
  | unbrand _ _ h => exact h
  | casesOnSum _ _ _ _ _ e l r =>
    rw [Context.core_extend] at l r
    exact .matchSum e l r
  | bind _ _ _ a b => rw [Context.core_extend] at b; exact .letIn a b
  | all _ _ _ d h => rw [Context.core_extend] at h; exact .forallIn d h
  | tabulate _ _ _ d h => rw [Context.core_extend] at h; exact .mapOf d h

theorem Body.typed (b : Body Γ a t) : HasActionTypeM .empty Γ.core (b.emit n) t.core := by
  induction b with
  | give h => exact .ret h.typed
  | require h _ ih => exact .req h.typed ih
  | call _ _ h _ ih => rw [Context.core_extend] at ih; exact .letAct h.typed ih
  | either _ _ l r => exact .anyCons l (.anyCons r .anyNil)
  | over _ d _ h => rw [Context.core_extend] at h; exact .oneOf d.typed h
  | each _ _ h => rw [Context.core_extend] at h; exact .oneOf atoms_typed h

theorem atoms_eval (ns : List Nat) : evalM cfg .empty ρ (atoms ns) = .ok (.set (domain ns)) := by
  induction ns <;> simp_all [atoms, evalM, domain]

theorem every_eq (f : Val → EvalRes) (xs : List Val) : evalForallList f xs = every f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalForallList, every, ih]
    cases f x with
    | err => rfl
    | ok v =>
      cases v <;> try rfl
      rename_i b
      cases b <;> rfl

theorem rows_eq (f : Val → EvalRes) (xs : List Val) : evalMapOfList f xs = rows f xs := by
  induction xs <;> simp_all [evalMapOfList, rows] <;> rfl

theorem collect_eq (f : Val → Outcomes) (xs : List Val) :
    evalAction.evalOneOfList f xs = collect f xs := by
  induction xs <;> simp_all [evalAction.evalOneOfList, collect, together]

theorem number_eq (z : Int) : cfg.ints.chk z = number z := by
  simp [cfg, IntMode.chk, inI64b, number]

private theorem keepHead (x : Val) (xs : List Val) :
    ∃ ys, dedupSorted (x :: xs) = x :: ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons y ys ih =>
    by_cases same : x = y
    · subst y
      simpa only [dedupSorted, ↓reduceIte] using ih
    · exact ⟨_, by rw [dedupSorted, ite_eq_right same]⟩

private theorem canonical (xs : List Val) (sorted : IsSorted xs) :
    sortVals (dedupSorted xs) = dedupSorted xs ∧
    dedupSorted (dedupSorted xs) = dedupSorted xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x rest ih =>
    cases rest with
    | nil => exact ⟨rfl,rfl⟩
    | cons y tail =>
      rw [IsSorted] at sorted
      obtain ⟨hs,hd⟩ := ih sorted.2
      by_cases eq : x = y
      · rw [dedupSorted, ite_eq_left eq]
        exact ⟨hs,hd⟩
      have lt := (Val.lt_trichotomy x y).resolve_right
        (fun h => h.elim eq (sorted.1 y List.mem_cons_self))
      obtain ⟨ys, head⟩ := keepHead y tail
      rw [dedupSorted, ite_eq_right eq]
      constructor
      · rw [sortVals, hs, head, insertSorted, ite_eq_left lt]
      · rw [head] at hd ⊢
        rw [dedupSorted, ite_eq_right eq, hd]

theorem canon_idem (xs : List Val) : canonSet (canonSet xs) = canonSet xs := by
  obtain ⟨hs,hd⟩ := canonical _ (sortVals_sorted xs)
  unfold canonSet
  rw [hs,hd]

theorem Value.preserves (v : Value Γ e t) :
    evalM cfg .empty ρ (v.emit n) = e.eval n ρ := by
  induction v generalizing ρ with
  | @singleton _ a _ v ih =>
    simp only [emit, evalM, ih, Term.eval]
    cases a.eval n ρ <;> rfl
  | @len _ a _ _ v ih =>
    simp only [emit, evalM, ih, Term.eval]
    cases a.eval n ρ with
    | err => rfl
    | ok x => cases x <;> try rfl
              simp only [canon_idem]
  | _ => simp_all only [emit, Term.eval, evalM, number_eq, atoms_eval, every_eq, rows_eq] <;> try rfl

theorem Body.preserves (v : Body Γ a t) :
    evalActionM cfg ρ (v.emit n) = a.run n ρ := by
  induction v generalizing ρ <;>
    simp_all only [emit, evalActionM, evalActionsM, Step.run, Value.preserves, atoms_eval,
      collect_eq, together, List.append_nil, Bool.or_false] <;> try rfl

end F0029.Machine
