import Pipeline.Surface.Tr.Preservation.ModelOverlay

/-! Experimental F0019 / #249. Follow actual file-local parent links,
then prove the two nested loops of Check.resolveModel implement compose. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Extension
open _root_.Surface
open _root_.Surface.Check (modelKey)

abbrev D := Except Check.Diag
abbrev Models := List ModelItem
abbrev Cursor := Models × ModelItem × Bool

def find (ms : Models) (name : String) : Option ModelItem :=
  ms.find? (·.name.text == name)

/-- Parents run from immediate parent to root. The visited prefix makes
acyclicity local, even when the file contains other, unrelated models. -/
inductive Links (ms : Models) : Models → ModelItem → Models → Prop
  | root {seen m} (last : m.base = none) : Links ms seen m []
  | up {seen : Models} {m p : ModelItem} {b : Ident} {rest}
      (base : m.base = some b) (parent : find ms b.text = some p)
      (fresh : p.name.text ∉ seen.map (·.name.text))
      (more : Links ms (seen ++ [p]) p rest) : Links ms seen m (p :: rest)

def distinct (ms : Models) := (ms.map (·.name.text)).Nodup

/-- A root can supply a spec. Children in this fragment inherit it or
use direct settings. Installing a new spec has separate reset semantics. -/
structure Layers (ms : Models) : Prop where
  unique : ∀ m ∈ ms, (m.entries.map modelKey).Nodup
  direct : ∀ m ∈ ms.tail, "spec" ∉ m.entries.map modelKey

private theorem collect {α : Type} (key : α → String) (xs : List α)
    (nd : (xs.map key).Nodup)
    (step : α → List String → D (ForInStep (List String)))
    (add : ∀ e acc, key e ∉ acc → step e acc = .ok (.yield (key e :: acc)))
    (acc : List String) (fresh : ∀ e ∈ xs, key e ∉ acc) :
    forIn xs acc step = .ok ((xs.map key).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    obtain ⟨he,hs⟩ := List.forall_mem_cons.mp fresh
    rw [List.forIn_cons,add e acc he]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih nd.2
    intro a ha
    simp only [List.mem_cons,not_or]
    exact ⟨fun eq => nd.1 (List.mem_map.mpr ⟨a,ha,eq⟩),hs a ha⟩

private theorem climb {ms seen rest : Models} {m : ModelItem}
    (links : Links ms seen m rest) (step : Nat → Cursor → D (ForInStep Cursor))
    (finish : ∀ j xs x, x.base = none →
      step j (xs,x,false) = .ok (.done (xs,x,true)))
    (next : ∀ j xs x b p, x.base = some b → find ms b.text = some p →
      p.name.text ∉ xs.map (·.name.text) →
      step j (xs,x,false) = .ok (.yield (xs ++ [p],p,false)))
    (start n stride : Nat) (bound : rest.length < n) :
    ∃ root, forIn (List.range' start n stride) (seen,m,false) step =
      .ok (seen ++ rest,root,true) := by
  induction links generalizing start n with
  | @root seen m last =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨m,?_⟩
      rw [List.range'_succ,List.forIn_cons,finish _ _ _ last,List.append_nil]
      rfl
  | @up seen m p b rest base parent fresh more ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨r,hit⟩ := ih (start+stride) n (by simpa using bound)
      refine ⟨r,?_⟩
      rw [List.range'_succ,List.forIn_cons,next _ _ _ _ _ base parent fresh]
      rw [List.append_assoc,List.singleton_append] at hit
      exact hit

private theorem store (es : List Entry) (step : Entry → Table → D (ForInStep Table))
    (add : ∀ e a ks, ks.lookup (modelKey e) = none →
        step e (a,ks) = .ok (.yield (a.push e,ks ++ [(modelKey e,a.size)])))
    (replace : ∀ e a ks i, ks.lookup (modelKey e) = some i →
        step e (a,ks) = .ok (.yield (a.set! i e,ks)))
    {t : Table} {v : View} (inv : Indexed t v) :
    ∃ u, forIn es t step = .ok u ∧ Indexed u (overlay v es) := by
  induction es generalizing t v with
  | nil => exact ⟨t,rfl,inv⟩
  | cons e es ih =>
    obtain ⟨a,ks⟩ := t
    rw [List.forIn_cons]
    cases slot : ks.lookup (modelKey e) with
    | none =>
      rw [add e _ _ slot]
      exact ih (inv.add e slot)
    | some i =>
      rw [replace e _ _ _ slot]
      exact ih (inv.replace e slot)

private theorem merge (ms : Models) (layers : Layers ms)
    (step : ModelItem → Table → D (ForInStep Table))
    (layer : ∀ m a ks v, Indexed (a,ks) v → (m.entries.map modelKey).Nodup →
      ("spec" ∉ m.entries.map modelKey ∨ ks = []) →
      ∃ t, step m (a,ks) = .ok (.yield t) ∧ Indexed t (overlay v m.entries)) :
    ∃ t, forIn ms (#[],[]) step = .ok t ∧ Indexed t (compose ms) := by
  suffices aux : ∀ (xs : Models) t v, Indexed t v →
      (∀ m ∈ xs, (m.entries.map modelKey).Nodup) →
      (∀ m ∈ xs, "spec" ∉ m.entries.map modelKey) →
      ∃ out, forIn xs t step = .ok out ∧
        Indexed out (xs.foldl (fun r m => overlay r m.entries) v) by
    cases ms with
    | nil => exact ⟨_,rfl,Indexed.empty⟩
    | cons m ms =>
      obtain ⟨t,hit,ok⟩ := layer m _ _ _ Indexed.empty (layers.unique m (by simp)) (.inr rfl)
      rw [List.forIn_cons,hit]
      exact aux ms _ _ ok (fun x hx => layers.unique x (by simp [hx])) layers.direct
  intro xs
  induction xs with
  | nil => exact fun _ _ h _ _ => ⟨_,rfl,h⟩
  | cons x xs ih =>
    rintro ⟨a,ks⟩ v h nd direct
    obtain ⟨u,hit,ok⟩ := layer x _ _ _ h (nd x (by simp)) (.inl (direct x (by simp)))
    rw [List.forIn_cons,hit]
    exact ih _ _ ok (fun y hy => nd y (by simp [hy])) (fun y hy => direct y (by simp [hy]))

/-- File declarations and an acyclic path suffice. The proof does not
assume a successful resolution, slot positions or a pre-flattened model. -/
theorem resolve {f : _root_.Surface.File} {m : ModelItem} {ps : Models}
    (unique : distinct (Effects.models f))
    (target : find (Effects.models f) m.name.text = some m)
    (links : Links (Effects.models f) [m] m ps) (depth : ps.length < checkDepth)
    (layers : Layers (m :: ps).reverse) :
    ∃ es, Check.resolveModel f m.name.text = .ok ⟨m.name,m.span,es⟩ ∧
      Represents es (compose (m :: ps).reverse) := by
  unfold Check.resolveModel
  generalize hm : f.items.filterMap (fun | .model m => some m | _ => none) = ms
  have eq : Effects.models f = ms := hm
  rw [eq] at unique target links
  unfold distinct at unique
  unfold find at target
  dsimp only
  rw [collect _ _ unique]
  · simp only [target]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    generalize hs : (fun (_ : Nat) (_ : Cursor) => _) = walk
    have stop : ∀ j xs x, x.base = none →
        walk j (xs,x,false) = .ok (.done (xs,x,true)) := by
      intro j xs x last
      rw [← hs]
      simp only [last]
      rfl
    have up : ∀ j xs x b p, x.base = some b → find ms b.text = some p →
        p.name.text ∉ xs.map (·.name.text) →
        walk j (xs,x,false) = .ok (.yield (xs ++ [p],p,false)) := by
      intro j xs x b p base parent fresh
      have safe : (xs.any fun v => v.name.text == p.name.text) ≠ true := by
        simpa [List.any_eq_true] using fresh
      unfold find at parent
      rw [← hs]
      simp only [base,parent,safe]
      rfl
    have enough : ps.length < ([:checkDepth] : Std.Legacy.Range).size := by
      rw [show ([:checkDepth] : Std.Legacy.Range).size = checkDepth by decide]
      exact depth
    obtain ⟨root,done⟩ := climb links walk stop up 0 _ 1 enough
    erw [done]
    generalize hu : (fun (_ : ModelItem) (_ : Table) => _) = insert
    simp only [Bind.bind,Except.bind,↓reduceIte,List.singleton_append]
    suffices h : ∀ x a ks v, Indexed (a,ks) v → (x.entries.map modelKey).Nodup →
        ("spec" ∉ x.entries.map modelKey ∨ ks = []) →
        ∃ t, insert x (a,ks) = .ok (.yield t) ∧ Indexed t (overlay v x.entries) by
      obtain ⟨t,hit,inv⟩ := merge _ layers insert h
      rw [hit]
      exact ⟨_,rfl,inv.represents⟩
    intro x a ks v inv nd ok
    rw [← hu]
    dsimp only
    rw [collect _ _ nd]
    · generalize putEq : (fun (_ : Entry) (_ : Table) => _) = put
      have add : ∀ e a ks, ks.lookup (modelKey e) = none →
          put e (a,ks) = .ok (.yield (a.push e,ks ++ [(modelKey e,a.size)])) := by
        intro e a ks fresh
        rw [← putEq]
        simp only [fresh]
        rfl
      have replace : ∀ e a ks i, ks.lookup (modelKey e) = some i →
          put e (a,ks) = .ok (.yield (a.set! i e,ks)) := by
        intro e a ks i pos
        rw [← putEq]
        simp only [pos]
        rfl
      obtain ⟨u,stored,valid⟩ := store x.entries put add replace inv
      refine ⟨u,?_,valid⟩
      rcases ok with direct | empty
      · simp only [Bind.bind,Except.bind,List.append_nil,List.contains_iff_mem,List.mem_reverse,
          direct,↓reduceIte,stored]
        rfl
      · subst ks
        simp only [Bind.bind,Except.bind,List.append_nil,List.forIn_cons,List.forIn_nil,
          List.lookup_nil,ite_self,pure,Except.pure,stored]
    · intro e a fresh
      simp [fresh]; rfl
    · simp
  · intro e a fresh
    simp [fresh]; rfl
  · simp

end Pipeline.Surface.Tr.Fragment.Preservation.Extension
