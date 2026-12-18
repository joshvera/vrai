import Pipeline.Surface.Tr.Whole.Records.BodyBoundDescent

/-! F0019, #440. Follow a stored endpoint through successful checker
visits. The protected occurrence belongs to the endpoint's file,
even inside a specialization. Track only reusable type syntax here.
Reading a unit for its path does not require its model to be disjoint. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

variable {ρ : SlotRole}

private theorem payloadGood {x : Expr} {adj : Bool} {k : FocusFor ρ} {u : Nat}
    (ok : Good k x) : Good k (Check.boundPayload x u adj).1 := by
  unfold Check.boundPayload
  split
  · split
    · rcases ok with hole | away
      · contradiction
      right
      intro live
      obtain ⟨n,run⟩ := away live
      refine ⟨n,?_⟩
      rw [BodyLimits.Occurrence.visit] at run ⊢
      exact run
    · exact ok
  · exact ok

variable {key : String} {n : FocusFor ρ} {s t : St}

/-- Only the syntax tables are needed at a first write. Later writes
to other keys need no absence hypothesis. -/
structure Inputs (n : FocusFor ρ) (s : St) : Prop where
  names : Good n s.names
  consts : Good n s.consts
  structs : Good n s.genericStructs
  types : Good n s.genericTypes
  impls : Good n s.genericImpls
  builtin : Good n s.builtinImpls

/-- The incoming key may be absent, or already carry a disjoint expression.
Only recordBound can change that alternative. -/
structure Frame (key : String) (n : FocusFor ρ) (s : St) : Prop extends Inputs n s where
  home : n.home s.cur = n
  stored : ∀ e u adj, s.boundExprs.get? key = some (e,u,adj) → Good (n.home u) e

theorem Frame.move (h : Frame key n s) (cur : t.cur = s.cur)
    (names : t.names = s.names) (consts : t.consts = s.consts)
    (structs : t.genericStructs = s.genericStructs) (types : t.genericTypes = s.genericTypes)
    (impls : t.genericImpls = s.genericImpls) (builtin : t.builtinImpls = s.builtinImpls)
    (bounds : t.boundExprs = s.boundExprs) : Frame key n t := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> first
    | rw [cur]; exact h.home
    | rw [names]; exact h.names
    | rw [consts]; exact h.consts
    | rw [structs]; exact h.structs
    | rw [types]; exact h.types
    | rw [impls]; exact h.impls
    | rw [builtin]; exact h.builtin
    | rw [bounds]; exact h.stored

theorem Frame.switch (h : Frame key n s) (u : Nat) :
    Frame key (n.home u) {s with cur := u} :=
  ⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin⟩,rfl,h.stored⟩

theorem Frame.record {x : Expr} {adj name k} (h : Frame key n s) (ok : Good n x)
    (run : Check.recordBound s (Check.boundPayload x s.cur adj) name = .ok (k,t)) :
    Frame key n t := by
  have stored : ∀ e u dec, t.boundExprs.get? key = some (e,u,dec) → Good (n.home u) e := by
    intro e u dec found
    cases old : s.boundExprs.get? key with
    | some v =>
      have keep := (BodyLimits.recordBound_preserves run)
      have same : t.boundExprs.get? key = some v := by
        by_cases eq : key = k
        · subst k
          unfold Check.recordBound at run
          dsimp only at run
          repeat' first | split at run | contradiction | (cases run; exact old) | (cases run; grind)
        · rw [(keep.2.1 key eq).1,old]
      exact h.stored e u dec (old.trans (same.symm.trans found))
    | none =>
      have hit : Inserted key (e,u,dec) s t := ⟨old,found⟩
      have eq := (hit.record run).2
      have unit : u = s.cur := by
        change (e,u,dec).2.1 = s.cur
        rw [eq]
        unfold Check.boundPayload
        split <;> first | rfl | split <;> rfl
      rw [unit]
      change Good (n.home s.cur) (e,u,dec).1
      rw [eq]
      exact payloadGood (by rwa [h.home])
  unfold Check.recordBound at run
  dsimp only at run
  repeat' first | split at run | contradiction |
    (cases run; exact ⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin⟩,h.home,stored⟩)

variable {α β : Type} [Support α] [Support β]

def Safe (key : String) (n : FocusFor ρ) (f : M α) :=
  ∀ ⦃s⦄, Frame key n s → ∀ ⦃v t⦄, f.run s = .ok (v,t) → Frame key n t ∧ Good n v

variable {f : M α} {next : α → M β}

theorem seq (left : Safe key n f) (right : ∀ x, Good n x → Safe key n (next x)) :
    Safe key n (f >>= next) := by
  intro s entry v t run
  obtain ⟨x,b,first,rest⟩ := bindRun run
  obtain ⟨mid,ok⟩ := left entry first
  exact right x ok mid rest

theorem read {next : St → M α} (body : ∀ s, Frame key n s →
    Good n s.names → Good n s.consts → Good n s.genericStructs → Good n s.genericTypes →
    Good n s.genericImpls → Good n s.builtinImpls → Safe key n (next s)) :
    Safe key n (get >>= next) := fun {_} h => body _ h h.names h.consts h.structs h.types h.impls h.builtin h

theorem readUnit {next : Check.SrcUnit → M α} (body : ∀ x, Safe key n (next x)) :
    Safe key n (Check.unit >>= next) := by
  intro s h v t run
  simp only [Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
  exact body s.units[s.cur]! h run

theorem ret {x : α} (ok : Good n x) : Safe key n (pure x) := by
  intro s h v t run; cases run; exact ⟨h,ok⟩

theorem failure {d : Check.Diag} : Safe key n (throw d : M α) := by
  intro s h v t run; contradiction

theorem update {g : St → St} (post : ∀ s, Frame key n s → Frame key n (g s)) :
    Safe key n (modify g) := by
  intro s h v t run; cases run; exact ⟨post _ h,trivial⟩

theorem assign (h : Frame key n s) : Safe key n (set s) := by
  intro b pre v t run; cases run; exact ⟨h,trivial⟩

theorem attempt {g : Check.Diag → M α} (ok : Safe key n f) (err : ∀ d, Safe key n (g d)) :
    Safe key n (tryCatch f g) := by
  intro s h v t run
  change tryCatch (f.run s) (fun d => (g d).run s) = _ at run
  cases first : f.run s with
  | error d => rw [first] at run; exact err d h run
  | ok _ => rw [first] at run; exact ok h (first.trans run)

theorem loop {xs : List α} {init : β} {step : α → β → M (ForInStep β)} {home : FocusFor ρ}
    (items : Good home xs) (acc : Good n init)
    (body : ∀ x a, Good home x → Good n a → Safe key n (step x a)) :
    Safe key n (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret acc
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine seq (body x init (items _ (.head _)) acc) ?_
    rintro (a | a) ha
    · exact ret ha
    · exact ih (fun _ m => items _ (.tail _ m)) ha

theorem each {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (items : Good n xs) (acc : Good n init)
    (body : ∀ x a, Good n x → Good n a → Safe key n (step x a)) :
    Safe key n (forIn xs init step) := loop items acc body

theorem rangeLoop {xs : Std.Legacy.Range} {init : β} {step : Nat → β → M (ForInStep β)}
    (acc : Good n init) (body : ∀ x a, Good n a → Safe key n (step x a)) :
    Safe key n (forIn xs init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact each (fun _ _ => trivial) acc fun x a _ => body x a

theorem listMap {xs : List α} {step : α → M β}
    (items : Good n xs) (body : ∀ x, Good n x → Safe key n (step x)) :
    Safe key n (xs.mapM step) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact ret (by intro _ m; contradiction)
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact seq (body x (items _ (.head _))) fun _ h =>
      seq (ih (fun _ m => items _ (.tail _ m))) fun _ tail => ret (Good.cons h tail)

theorem optMap {x : Option α} {step : α → M β}
    (items : Good n x) (body : ∀ a, Good n a → Safe key n (step a)) :
    Safe key n (x.mapM step) := by
  cases x with
  | none => exact ret (by intro _ h; contradiction)
  | some a =>
    rw [Option.mapM_some,← bind_pure_comp]
    exact seq (body a (items a rfl)) fun _ h => ret (Good.some h)

theorem findM {xs : List α} {step : α → M Bool}
    (items : Good n xs) (body : ∀ x, Good n x → Safe key n (step x)) :
    Safe key n (xs.findM? step) := by
  induction xs with
  | nil => exact ret (by intro _ m; contradiction)
  | cons x xs ih =>
    rw [List.findM?]
    refine seq (body x (items _ (.head _))) ?_
    rintro (_ | _) _
    · exact ih (fun _ m => items _ (.tail _ m))
    · exact ret (Good.some (items _ (.head _)))

theorem Safe.inUnit {u} (out : ∀ a : α, Good (n.home u) a → Good n a)
    (body : Safe key (n.home u) f) : Safe key n (Check.inUnit u f) := by
  intro s h v t run
  obtain ⟨y,inner,rfl⟩ := Pass.inUnitEffect run
  obtain ⟨last,ok⟩ := body (h.switch u) inner
  exact ⟨⟨⟨last.names,last.consts,last.structs,last.types,last.impls,last.builtin⟩,h.home,last.stored⟩,
    out v ok⟩

theorem Safe.inDeclaration {u sub} (out : ∀ a : α, Good n a)
    (body : Safe key (n.home u) f) : Safe key n (Check.inDeclaration u sub f) := by
  intro s h v t run
  obtain ⟨y,inner,rfl⟩ := declarationExit run
  have entry : Frame key (n.home u) (declarationStart s u sub) :=
    ⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin⟩,rfl,h.stored⟩
  have last := (body entry inner).1
  exact ⟨⟨⟨last.names,last.consts,last.structs,last.types,last.impls,last.builtin⟩,h.home,last.stored⟩,
    out v⟩

theorem seqUnit {f : M Unit} {k : Unit → M β} (x : Safe key n f) (y : Safe key n (k ())) :
    Safe key n (f >>= k) := seq x (fun _ _ => y)

theorem either {c : Prop} [Decidable c] {g : M α}
    (x : c → Safe key n f) (y : ¬c → Safe key n g) :
    Safe key n (if c then f else g) := by split <;> solve_by_elim

theorem dependent {c : Prop} [Decidable c] {f : c → M α} {g : ¬c → M α}
    (x : ∀ h, Safe key n (f h)) (y : ∀ h, Safe key n (g h)) :
    Safe key n (if h : c then f h else g h) := by split <;> solve_by_elim

theorem arrayLoop {xs : Array α} {init : β} {step : α → β → M (ForInStep β)}
    (items : Good n xs) (acc : Good n init)
    (body : ∀ a c, Good n a → Good n c → Safe key n (step a c)) :
    Safe key n (forIn xs init step) := by
  rw [← Array.forIn_toList]; exact each items acc body

theorem eachSpan {β : Type} [Support β] {xs : Array Span} {init : β}
    {step : Span → β → M (ForInStep β)}
    (items : Good n xs) (acc : Good n init)
    (body : ∀ a c, n.clear a → Good n c → Safe key n (step a c)) :
    Safe key n (forIn xs init step) := by
  rw [← Array.forIn_toList]
  change ∀ x ∈ xs.toList, n.clear x at items
  generalize xs.toList = l at *
  induction l generalizing init with
  | nil => rw [List.forIn_nil]; exact ret acc
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (body x init (items _ (.head _)) acc)
    intro out good
    cases out with
    | done v => exact ret good
    | yield v => exact ih good (fun _ i => items _ (.tail _ i))

theorem arrayMap {xs : Array α} {step : α → M β}
    (items : Good n xs) (body : ∀ a, Good n a → Safe key n (step a)) :
    Safe key n (xs.mapM step) := by
  rw [Array.mapM_eq_mapM_toList,← bind_pure_comp]
  exact seq (listMap items body) fun bs h => ret (by
    change Good n bs.toArray.toList; simpa using h)

omit [Support α] in
theorem allFor {xs : List α} {step : α → M Bool}
    (body : ∀ a, Safe key n (step a)) : Safe key n (xs.allM step) := by
  induction xs with
  | nil => apply ret; trivial
  | cons a xs ih =>
    rw [List.allM_cons]
    exact seq (body a) fun _ _ => either (fun _ => ih) (fun _ => ret trivial)

theorem Safe.discard (h : Safe key n f) : Safe key n (discard f) :=
  seq h (fun _ _ => ret trivial)

theorem simple (keep : BodyExpr.Lexical.Keeps (Frame key n) f) (out : ∀ v : α, Good n v) :
    Safe key n f := fun {_} h {_ _} ok => ⟨keep h ok,out _⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
