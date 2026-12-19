import ModelEvidence
import TypedTLA.TypingM

namespace F0029.Machine
open TypedTLA

theorem Context.core_extend (Γ : Context) (x : String) (t : Shape) :
    (Γ.extend x t).core = Γ.core.extend x t.core := by
  funext y
  by_cases h : y = x <;> simp [core,extend,TyEnv.extend,h]

theorem Context.core_receiver (t : Shape) :
    (Context.receiver t).core = TyEnv.extend (fun _ => none) "self" t.core :=
  Context.core_extend _ _ _

def atoms : List Nat → Expr
  | [] => .setEmpty
  | k :: ks => .setInsert (.atomLit k) (atoms ks)

def Signatures.core (Φ : Signatures) : FnTyEnv :=
  fun k => (Φ k).map fun (a,r) => (a.core,r.core)

theorem Signatures.core_bind (Φ : Signatures) (key : String) (a r : Shape) :
    (Φ.bind key a r).core = Φ.core.extend key a.core r.core := by
  funext k
  by_cases h : k = key <;> simp [core, bind, FnTyEnv.extend, h]

def ValueIn.emit (n : Nat) : ValueIn Φ Γ e t → Expr
  | .piece p => p.emit
  | .widen a => a.emit n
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
  | .lt a b => .lt (a.emit n) (b.emit n)
  | .add a b => .add (a.emit n) (b.emit n)
  | .index a b => .mapIdx (a.emit n) (b.emit n)
  | .emptySeq => .seqEmpty
  | .head a => .head (a.emit n)
  | .tail a => .tail (a.emit n)
  | .seqOne a => .seqSingle (a.emit n)
  | .append a b => .seqAppend (a.emit n) (b.emit n)
  | .size a => .seqLen (a.emit n)
  | .slice a b c => .seqSlice (a.emit n) (b.emit n) (c.emit n)
  | .atIndex a b => .seqIdx (a.emit n) (b.emit n)
  | .update a b c => .mapUpdate (a.emit n) (b.emit n) (c.emit n)
  | .len a => .setCard (.mapDom (a.emit n))
  | .atomAt i => .atomLit i
  | .emptyMap _ _ => .mapEmpty
  | .times a b => .mul (a.emit n) (b.emit n)
  | .quot a b => .div (a.emit n) (b.emit n)
  | .rem a b => .mod (a.emit n) (b.emit n)
  | .power a => .powerset (a.emit n)
  | .flatten a => .bigUnion (a.emit n)
  | .keys a => .mapDom (a.emit n)
  | .allMaps a b => .setMaps (a.emit n) (b.emit n)
  | .collectSet x d p a => .comp x (d.emit n) (p.emit n) (a.emit n)
  | .pick x d p => .choose x (d.emit n) (p.emit n)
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
  | .invoke key _ e => .call key (e.emit n)
  | .recursive key x _ _ b e => .letRec key x (b.emit n) (e.emit n)

def Body.emit (n : Nat) : Body Γ a t → Action
  | .give s => .ret (s.emit n)
  | .require e b => .req (e.emit n) (b.emit n)
  | .letVal x a b | .call _ x a b => .letAct x (a.emit n) (b.emit n)
  | .either a b => .any [a.emit n, b.emit n]
  | .over x d b => .oneOf x (d.emit n) (b.emit n)

theorem atoms_typed : HasTypeM Φ Γ (atoms ns) (.set .atom) := by
  induction ns with
  | nil => exact .setEmpty
  | cons _ _ ih => exact .setInsert .atomLit ih

theorem ValueIn.typed (v : ValueIn Φ Γ e t) : HasTypeM Φ.core Γ.core (v.emit n) t.core := by
  induction v with
  | piece p => exact p.typed
  | widen _ h => exact h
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
  | lt _ _ l r => exact .lt l r
  | add _ _ l r => exact .add l r
  | index _ _ a b => exact .mapIdx a b
  | emptySeq => exact .seqEmpty
  | head _ a => exact .head a
  | tail _ a => exact .tail a
  | seqOne _ a => exact .seqSingle a
  | append _ _ a b => exact .seqAppend a b
  | size _ a => exact .seqLen a
  | slice _ _ _ a b c => exact .seqSlice a b c
  | atIndex _ _ a b => exact .seqIdx a b
  | update _ _ _ a b c => exact .mapUpdate a b c
  | len _ a => exact .setCard (.mapDom a)
  | atomAt => exact .atomLit
  | emptyMap => exact .mapEmpty
  | times _ _ l r => exact .mul l r
  | quot _ _ l r => exact .div l r
  | rem _ _ l r => exact .mod l r
  | power _ h => exact .powerset h
  | flatten _ h => exact .bigUnion h
  | keys _ h => exact .mapDom h
  | allMaps _ _ l r => exact .setMaps l r
  | collectSet _ _ _ _ d p b => rw [Context.core_extend] at p b; exact .comp d p b
  | pick _ _ _ d h => rw [Context.core_extend] at h; exact .choose d h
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
  | invoke _ found _ h => exact .call (by simp [Signatures.core,found]) h
  | recursive _ _ _ _ _ _ b e =>
    rw [Context.core_extend,Signatures.core_bind] at b
    rw [Signatures.core_bind] at e
    exact .letRec b e

theorem Value.typed (v : Value Γ e t) : HasTypeM .empty Γ.core (v.emit n) t.core :=
  ValueIn.typed v

theorem Body.typed (b : Body Γ a t) : HasActionTypeM .empty Γ.core (b.emit n) t.core := by
  induction b with
  | give h => exact .ret h.typed
  | require h _ ih => exact .req h.typed ih
  | letVal _ h _ ih | call _ _ h _ ih => rw [Context.core_extend] at ih; exact .letAct h.typed ih
  | either _ _ l r => exact .anyCons l (.anyCons r .anyNil)
  | over _ d _ h => rw [Context.core_extend] at h; exact .oneOf d.typed h

theorem atoms_eval (ns : List Nat) : evalM machineCfg δ ρ (atoms ns) = .ok (.set (domain ns)) := by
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

theorem buildSet_eq (p f : Val → EvalRes) (xs : List Val) :
    evalCompList p f xs = buildSet p f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalCompList, buildSet, ih]
    cases p x with
    | err => rfl
    | ok v =>
      cases v <;> try rfl
      rename_i b
      cases b <;> rfl

theorem selectFirst_eq (p : Val → EvalRes) (xs : List Val) :
    evalChooseSorted p xs = selectFirst p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalChooseSorted, selectFirst, ih]
    cases p x with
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

theorem runCalls_eq (step : (Val → EvalRes) → Val → EvalRes) (fuel : Nat) :
    TypedTLA.unfold step fuel = runCalls step fuel := by
  induction fuel with
  | zero => rfl
  | succ _ ih => funext v; rw [TypedTLA.unfold, runCalls, ih]

theorem window_eq (xs : List Val) (lo hi : Int) :
    (match sliceVals xs lo hi with
     | some ys => EvalRes.ok (.seq ys)
     | none => .err) = window xs lo hi := by
  unfold sliceVals window
  by_cases valid : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ xs.length
  · rw [ite_eq_left valid,ite_eq_right (by omega)]
  · rw [ite_eq_right valid,ite_eq_left (by omega)]

theorem ValueIn.preserves (v : ValueIn Φ Γ e t) (δ : FnEnv) :
    evalM machineCfg δ ρ (v.emit n) = e.evalIn n δ ρ := by
  induction v generalizing ρ δ with
  | piece p => exact p.preserves
  | @singleton _ _ a _ v ih =>
    simp only [emit, evalM, ih, Term.evalIn]
    cases a.evalIn n δ ρ <;> rfl
  | @len _ _ a _ _ v ih =>
    simp only [emit, evalM, ih, Term.evalIn]
    cases a.evalIn n δ ρ with
    | err => rfl
    | ok x => cases x <;> try rfl
              simp only [canon_idem]
  | @slice _ _ s _ lo hi _ _ _ hs hl hh =>
    simp only [emit, evalM, hs, hl, hh, Term.evalIn]
    cases s.evalIn n δ ρ with
    | err => rfl
    | ok v =>
      cases v <;> try rfl
      cases lo.evalIn n δ ρ with
      | err => rfl
      | ok a =>
        cases a <;> try rfl
        cases hi.evalIn n δ ρ with
        | err => rfl
        | ok b => cases b <;> first | rfl | exact window_eq _ _ _
  | @atIndex _ _ s _ i _ _ hs hi =>
    simp only [emit, evalM, hs, hi, Term.evalIn]
    cases s.evalIn n δ ρ with
    | err => rfl
    | ok a =>
      cases a <;> try rfl
      rename_i xs
      cases i.evalIn n δ ρ with
      | err => rfl
      | ok b =>
        cases b <;> try rfl
        rename_i z
        by_cases neg : z < 0
        · simp [neg, Int.not_le.mpr neg]
        · by_cases inside : z.toNat < xs.length
          · simp [neg,Int.le_of_not_gt neg,inside]
          · simp [neg,inside]
  | recursive _ _ _ _ _ _ b e =>
    simp only [emit, evalM, Term.evalIn, e, b, runCalls_eq]
    rfl
  | _ => simp_all only [emit, Term.evalIn, evalM, Raw.literal_correct, atoms_eval, every_eq, rows_eq,
      buildSet_eq, selectFirst_eq] <;> try rfl

theorem Value.preserves (v : Value Γ e t) :
    evalM machineCfg .empty ρ (v.emit n) = e.eval n ρ :=
  ValueIn.preserves v .empty

theorem Body.preserves (v : Body Γ a t) :
    evalActionM machineCfg ρ (v.emit n) = a.run n ρ := by
  induction v generalizing ρ <;>
    simp_all only [emit, evalActionM, evalActionsM, Step.run, Value.preserves,
      collect_eq, together, List.append_nil, Bool.or_false] <;> try rfl

end F0029.Machine
