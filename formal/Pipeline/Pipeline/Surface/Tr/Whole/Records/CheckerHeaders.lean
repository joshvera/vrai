import Pipeline.Surface.Tr.Whole.Records.CheckerQueries

/-! The ordinary pass recomputes its headers and their keys. Only the
resolved source and the type name and generic struct indexes are read. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

structure Env (s t : St) : Prop where
  input : Stable s t
  names : t.names = s.names
  generic : t.genericStructs = s.genericStructs

variable {s t z : St} {α β : Type} {u : Nat}

theorem Env.refl (s : St) : Env s s := ⟨rfl,rfl,rfl⟩

theorem Env.trans (x : Env s t) (y : Env t z) : Env s z :=
  ⟨Eq.trans y.input x.input,y.names.trans x.names,y.generic.trans x.generic⟩

theorem Effect.env (h : Effect true s t) : Env s t :=
  ⟨h.input,(h.names rfl).1,(h.names rfl).2⟩

theorem Env.units (h : Env s t) : t.units = s.units :=
  congrArg BodyLimits.Cache.Source.units h.input

theorem Env.plain (h : Env s t) : t.plain = s.plain :=
  congrArg BodyLimits.Cache.Source.plain h.input

theorem Env.atUnit (h : Env s t) (i : Nat) : Env {s with cur := i} {t with cur := i} :=
  ⟨h.input,h.names,h.generic⟩

private def Reads (s t : St) (f : M α) :=
  ∃ x, f.run s = .ok (x,s) ∧ f.run t = .ok (x,t)

private theorem pureReads (x : α) : Reads s t (pure x) :=
  ⟨_,rfl,rfl⟩

private theorem bindReads {f : M α} {k : α → M β} (one : Reads s t f)
    (two : ∀ a, Reads s t (k a)) : Reads s t (f >>= k) := by
  obtain ⟨a,ha,hb⟩ := one
  obtain ⟨d,x,y⟩ := two a
  exact ⟨d,by rw [StateT.run_bind,ha,okBind,x],by rw [StateT.run_bind,hb,okBind,y]⟩

private theorem loopReads {xs : List α} {a : β} {f : α → β → M (ForInStep β)}
    (one : ∀ x b, Reads s t (f x b)) : Reads s t (forIn xs a f) := by
  induction xs generalizing a with
  | nil => rw [List.forIn_nil]; apply pureReads
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bindReads (one _ _)
    intro b; cases b
    · apply pureReads
    · apply ih

private theorem monoReads (h : Env s t) (cur : t.cur = s.cur) (i : ImplItem) :
    Reads s t (Check.monoImpl i) := by
  have head : Reads s t (Check.builtinHead i) := by
    unfold Check.builtinHead
    split
    · apply pureReads
    split
    · apply pureReads
    unfold Check.q Check.unit Reads
    simp only [StateT.run_bind,StateT.run_pure,StateT.run_get,pure_bind,cur,h.names,h.units]
    split <;> exact ⟨_,rfl,rfl⟩
  unfold Check.monoImpl
  apply bindReads head
  intro v
  unfold Check.q Check.unit Reads
  simp only [StateT.run_bind,StateT.run_pure,StateT.run_get,pure_bind,cur,h.generic,h.units]
  exact ⟨_,rfl,rfl⟩

private theorem itemsRead (h : Env s t) (cur : t.cur = s.cur) :
    Reads s t Check.fnItems := by
  unfold Check.fnItems
  apply bindReads (show Reads s t Check.unit from ⟨_,rfl,by
    change Except.ok (ε := Diag) (t.units[t.cur]!,t) = _
    rw [cur,h.units]⟩)
  intro v
  apply bindReads
  · apply loopReads
    intro i b
    cases i <;> dsimp only <;> try apply pureReads
    all_goals first | (split <;> apply pureReads) |
      (apply bindReads (monoReads h cur _); intro; split <;> apply pureReads)
  · intro; apply pureReads

private theorem qualifyRead (h : Env s t) (cur : t.cur = s.cur) (p : _root_.Surface.Path) :
    Reads s t (Check.qualify p) := by
  have paths (i : Nat) (xs : List Ident) :
      Check.scopedPath.go t i xs = Check.scopedPath.go s i xs := by
    induction i, xs using Check.scopedPath.go.induct t with
    | case1 i a b tail child hit ih =>
      rw [Check.scopedPath.go.eq_def t, Check.scopedPath.go.eq_def s,← h.units]
      simp only [hit, ih]
    | case2 i a b tail miss =>
      rw [Check.scopedPath.go.eq_def t, Check.scopedPath.go.eq_def s,← h.units]
      simp only [miss]
    | case3 _ _ miss =>
      rw [Check.scopedPath.go.eq_def t, Check.scopedPath.go.eq_def s]
      split <;> first | rfl | exact False.elim (miss _ _ _ rfl)
  unfold Check.qualify
  apply bindReads (show Reads s t (Check.scopedPath p) from ⟨_,rfl,by
    change Except.ok (ε := Diag) (Check.scopedPath.go t t.cur p.segments,t) = _
    rw [cur,paths]⟩)
  rintro ⟨i,rest⟩
  unfold Reads
  dsimp only
  repeat' first | (exact ⟨_,rfl,rfl⟩) | split |
    simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,h.plain,h.units]

private theorem keyRead (h : Env s t) (cur : t.cur = s.cur) (o i f) :
    Reads s t (Check.callableKey o f i) := by
  have q (n : String) : Reads s t (Check.q n) := by
    unfold Reads Check.q Check.unit
    simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,h.units,cur]
    exact ⟨_,rfl,rfl⟩
  unfold Check.callableKey
  split
  · exact bindReads (q _) fun _ => bindReads (qualifyRead h cur _) fun _ => pureReads _
  · split <;> apply q

def items (s : St) (u : Nat) : List Header :=
  (((Check.fnItems.run {s with cur := u}).toOption).map Prod.fst).getD []

def key (s : St) (u : Nat) (h : Header) : String :=
  let f := Check.callableKey h.1 h.2.2 h.2.1
  (((f.run {s with cur := u}).toOption).map Prod.fst).getD ""

theorem itemsRun (s : St) : Check.fnItems.run s = .ok (items s s.cur,s) := by
  obtain ⟨xs,run,_⟩ := itemsRead (.refl s) rfl
  unfold items
  change Check.fnItems.run s = .ok (((Check.fnItems.run s).toOption.map Prod.fst).getD [],s)
  rw [run]; rfl

theorem keyRun (s : St) (h : Header) :
    (Check.callableKey h.1 h.2.2 h.2.1).run s = .ok (key s s.cur h,s) := by
  obtain ⟨k,run,_⟩ := keyRead (.refl s) rfl h.1 h.2.1 h.2.2
  unfold key
  simp only [run]; rfl

theorem Env.itemsEq (h : Env s t) (u : Nat) : items t u = items s u := by
  obtain ⟨xs,a,d⟩ := itemsRead (h.atUnit u) rfl
  unfold items
  rw [a,d]; rfl

theorem Env.keyEq (h : Env s t) (u : Nat) (x : Header) : key t u x = key s u x := by
  obtain ⟨k,a,d⟩ := keyRead (h.atUnit u) rfl x.1 x.2.1 x.2.2
  unfold key
  dsimp only
  rw [a,d]; rfl

theorem localItems (s : St) (u : Nat) :
    (Check.inUnit u Check.fnItems).run s = .ok (items s u,s) := by
  unfold Check.inUnit
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure]
  generalize eq : ({s with cur := u} : St) = z
  change (tryCatch (Check.fnItems.run z) _ >>= _) = _
  rw [itemsRun,← eq]
  rfl

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
