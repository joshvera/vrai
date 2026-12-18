import Pipeline.Surface.Tr.Whole.Records.CheckerPieces

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
variable {α β κ : Type} [Bound α] [Bound β] {n m : Extent}

omit [Bound α] in
theorem mapMembers {xs : List α} {step : α → M β}
    (body : ∀ a ∈ xs, ∀ m, n ≤ m → Safe m (step a)) : Safe n (xs.mapM step) := by
  induction xs generalizing n with
  | nil => rw [List.mapM_nil]; exact ret Good.nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply seq (body _ (.head _) _ (Extent.refl _))
    intro a m le ha
    apply seq (ih fun i h j l => body i (.tail _ h) j (Extent.trans le l))
    intro bs j h hb
    exact ret (Good.cons (Bound.more h ha) hb)

omit [Bound α] in
theorem allFor {xs : List α} {step : α → M Bool}
    (body : ∀ a m, n ≤ m → Safe m (step a)) : Safe n (xs.allM step) := by
  induction xs generalizing n with
  | nil => apply ret; trivial
  | cons a xs ih =>
    rw [List.allM_cons]
    apply seq (body a _ (Extent.refl _))
    intro b m h _
    exact either (ih fun a l hl => body a l (Extent.trans h hl)) (ret trivial)

namespace Good

theorem optionMap {x : Option α} {f : α → β} (y : Good n x)
    (h : ∀ a, Good n a → Good n (f a)) : Good n (x.map f) := by
  cases x with
  | none => exact Good.none
  | some a => exact Good.some (h _ (unsome y))

theorem findSome {xs : List α} {f : α → Option β} (v : Good n xs)
    (h : ∀ a, Good n a → Good n (f a)) : Good n (xs.findSome? f) := by
  induction xs with
  | nil => exact Good.none
  | cons a xs ih =>
    rw [List.findSome?_cons]
    have hd := h _ (uncons v).1
    cases e : f a with
    | none => exact ih (uncons v).2
    | some b => rw [e] at hd; exact hd

theorem row {name kind} (h : Good n kind) : Good n (Check.TypeDef.mk name kind) := h

theorem atoms {names} : Good n (Check.DefKind.atoms names) := trivial
theorem abstractKind : Good n Check.DefKind.abstract := trivial
theorem fresh {ctx} : Good n (Check.freshBody ctx) :=
  ⟨Good.cons Good.nil Good.nil,Nominal.scalar True.intro,Good.none⟩

variable {t u : Check.Ty}
theorem coerceTy (x : Good n t) (y : Good n u) : Good n (Check.coerceTy t u) := by
  unfold Check.coerceTy
  repeat' first | assumption | exact Nominal.scalar True.intro | split

theorem coerce {v} (x : Good n v) (y : Good n u) : Good n (Check.coerce v u) := by
  unfold Check.coerce
  repeat' first | exact x | exact makeV (Good.coerceTy (val x) y) |
    exact makeV (Nominal.scalar True.intro) | split

theorem asTuple (x : Good n t) : Good n (Check.tupleTys? t) := by
  cases t <;> first | exact Good.none | exact Good.some (tupleTy x)

theorem siblingTy (x : Good n t) : Good n (Check.siblingTy t) := by
  induction t using Check.siblingTy.induct <;> rw [Check.siblingTy]
  · exact Nominal.scalar True.intro
  · apply makeOption; apply_assumption; exact optTy x
  · apply makeSet; apply_assumption; exact setTy x
  · apply makeSeq; apply_assumption; exact seqTy x
  · apply makeMap <;> apply_assumption
    · exact (mapTy x).1
    · exact (mapTy x).2
  · apply makeTuple; intro b i
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp i
    apply_assumption <;> first | assumption | exact tupleTy x _ h
  · exact x
  all_goals assumption

theorem erase (x : Good n t) : Good n (Check.erase t) := by
  induction t using Check.erase.induct <;> rw [Check.erase]
  · exact Nominal.scalar True.intro
  · exact Nominal.scalar True.intro
  · apply makeOption; apply_assumption; exact optTy x
  · apply makeSet; apply_assumption; exact setTy x
  · apply makeSeq; apply_assumption; exact seqTy x
  · apply makeMap <;> apply_assumption
    · exact (mapTy x).1
    · exact (mapTy x).2
  · apply makeTuple; intro b i
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp i
    apply_assumption <;> first | assumption | exact tupleTy x _ h
  · exact x
  all_goals assumption
end Good

theorem seqUnit {f : M Unit} {k : Unit → M β} (x : Safe n f)
    (y : ∀ a, Safe n (k a)) : Safe n (f >>= k) := by
  intro s h hs v t run
  obtain ⟨a,u,e,r⟩ := bindRun run
  obtain ⟨le,hu,_⟩ := x h hs e
  exact y _ le hu r

/-- Even a raw owner ID re-entering through a structural pattern is
allocated. The fallback row of an invalid index has no struct fields. -/
theorem seqRow {i : Nat} {k : Check.TypeDef → M β}
    (body : ∀ a m, n ≤ m → Good m a →
      (∀ {fs}, a.kind = .struct fs → Good m (Check.Ty.def_ i)) → Safe m (k a)) :
    Safe n (Check.defOf i >>= k) := by
  intro s h hs v t run
  obtain ⟨a,u,e,r⟩ := bindRun run
  cases e
  have valid : Good (extent s) s.types[i]! := Good.arrayBang hs.types (Good.row Good.atoms)
  have owner : ∀ {fs}, s.types[i]!.kind = .struct fs → Good (extent s) (Check.Ty.def_ i) := by
    intro fs eq
    by_cases lt : i < s.types.size
    · exact Nominal.single lt
    rw [getElem!_def,Array.getElem?_eq_none (Nat.le_of_not_gt lt)] at eq
    contradiction
  obtain ⟨large,post⟩ := body _ _ h valid owner (Extent.refl _) hs r
  exact ⟨Extent.trans h large,post⟩

namespace Good
theorem bv {s} : Good n (Check.bvType? s) := by
  unfold Check.bvType?
  dsimp only
  split <;> try split
  all_goals simp only [Option.bind_some,Option.bind_none]
  all_goals repeat' first | exact Good.none | exact Good.some (Nominal.scalar True.intro) | split

theorem bvLiteral {s} : Good n (Check.bvLiteral? s) := by
  unfold Check.bvLiteral?; exact bv (s := (s.dropWhile (fun c => c != 'u' && c != 'i')).toString)

omit [Bound α] in
private theorem bindOption {x : Option α} {f : α → Option β}
    (h : ∀ a, Good n (f a)) : Good n (x.bind f) := by
  cases x with
  | none => exact Good.none
  | some a => exact h a

theorem dec {s t} : Good n (Check.decimalType? s t) := by
  unfold Check.decimalType?
  simp only [Option.bind_eq_bind,Option.pure_def]
  repeat' first | exact Good.none | exact Good.some (Nominal.scalar True.intro) |
    (change Good _ (Option.bind _ _); apply bindOption; intros) | split

theorem probe {t} (v : Good n t) : Good n (Check.probeTy t) := by
  unfold Check.probeTy
  split
  · exact Nominal.scalar True.intro
  · exact Nominal.set (Nominal.scalar True.intro)
  · exact v

theorem operand {op t} (v : Good n t) : Good n (Check.operandTy op t) := by
  unfold Check.operandTy
  split <;> first | exact v | exact probe v

theorem arith {op l r} : Good n (Check.arithmeticTy op l r) := by
  unfold Check.arithmeticTy; dsimp only; exact branch (Nominal.scalar True.intro) (Nominal.scalar True.intro)

theorem siblings {t xs} (v : Good n t) : Good n (Check.joinSiblings t xs) := by
  unfold Check.joinSiblings
  split
  · exact v
  · exact siblingTy v

theorem alternative {x : Option α} {f : Unit → Option α}
    (v : Good n x) (h : ∀ u, Good n (f u)) : Good n (x.orElse f) := by
  cases x with
  | some a => exact v
  | none => exact h ()

theorem getBang [Inhabited α] {x : Option α} (v : Good n x)
    (d : Good n (default : α)) : Good n x.get! := by
  cases x with
  | some a => exact unsome v
  | none => exact d

theorem fold {xs : List α} {f : β → α → β} {b} (x : Good n xs) (y : Good n b)
    (v : ∀ b a, Good n b → Good n a → Good n (f b a)) : Good n (xs.foldl f b) := by
  induction xs generalizing b with
  | nil => exact y
  | cons a xs ih => exact ih (uncons x).2 (v _ _ y (uncons x).1)

theorem toArray {xs : List α} (h : Good n xs) : Good n xs.toArray := by
  change Good n xs.toArray.toList; simpa using h

theorem arrayPush {xs : Array α} {a} (v : Good n xs) (b : Good n a) : Good n (xs.push a) := by
  change Good n (xs.push a).toList
  rw [Array.toList_push]
  exact append v (cons b nil)

theorem toList {xs : Array α} (h : Good n xs) : Good n xs.toList := h

theorem mapArray {xs : Array α} {f : α → β} (h : Good n xs)
    (hf : ∀ a, Good n a → Good n (f a)) : Good n (xs.map f) := by
  change Good n (xs.map f).toList
  rw [Array.toList_map]; exact listMap h hf

theorem setArray {xs : Array α} {i : Nat} {a} (h : Good n xs) (v : Good n a) :
    Good n (xs.set! i a) := by
  change Good n (xs.set! i a).toList
  rw [Array.toList_set!]
  change Good n xs.toList at h
  generalize xs.toList = l at *
  induction l generalizing i with
  | nil => exact nil
  | cons x l ih =>
    cases i
    · exact cons v (uncons h).2
    · exact cons (uncons h).1 (ih (uncons h).2)

theorem filt {xs : List α} {f : α → Option β} (h : Good n xs)
    (hf : ∀ a, Good n a → Good n (f a)) : Good n (xs.filterMap f) := by
  intro b m
  obtain ⟨a,i,e⟩ := List.mem_filterMap.mp m
  exact hf a (h _ i) b e

theorem modifyArray {xs : Array α} {i : Nat} {f : α → α} (h : Good n xs)
    (hf : ∀ a, Good n a → Good n (f a)) : Good n (xs.modify i f) := by
  intro b mem
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList, Array.getElem?_modify] at hj
  split at hj
  · obtain ⟨a,heq,e⟩ := Option.map_eq_some_iff.mp hj
    exact e ▸ hf a (arrayIndex ‹Good n xs› a heq)
  · exact arrayIndex h b hj

theorem ctorHit {s key i j} (h : State n s) (hit : s.ctors.get? key = Option.some [(i,j)]) :
    Good n (Check.Ty.def_ i) := Nominal.single (h.ctors _ _ hit (i,j) (.head _))

theorem atomHit {s key xs i j} (h : State n s) (hit : s.atoms.get? key = Option.some xs)
    {want : Option Check.Ty}
    (sel : (match want with
      | Option.some (.def_ id) => xs.find? (fun a => a.1 == id)
      | _ => if xs.length == 1 then xs.head? else Option.none) = Option.some (i,j)) :
    Good n (Check.Ty.def_ i) := by
  apply Nominal.single
  apply h.atoms _ _ hit (i,j)
  split at sel
  · exact List.mem_of_find?_eq_some sel
  split at sel
  · cases xs with
    | nil => contradiction
    | cons a rest => cases sel; exact .head _
  · contradiction
end Good

theorem allArray {xs : Array α} (h : ∀ a : α, Good n a) : Good n xs :=
  allList h

theorem allTable [BEq κ] [Hashable κ] {xs : Std.HashMap κ α} (h : ∀ a : α, Good n a) :
    Good n xs := fun _ => allOpt h

theorem Good.insertIfNew [BEq κ] [Hashable κ] [LawfulBEq κ] {xs : Std.HashMap κ α} {k x}
    (h : Good n xs) (a : Good n x) : Good n (xs.insertIfNew k x) := by
  intro j
  rw [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew]
  split
  · exact Good.some a
  · rw [← Std.HashMap.get?_eq_getElem?]; exact h _

theorem Good.readBang [BEq κ] [Hashable κ] [LawfulBEq κ] [Inhabited α] {xs : Std.HashMap κ α} {x}
    (h : Good n xs) (d : Good n (default : α)) : Good n (xs.get! x) := by
  rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?]
  exact Good.getBang (h x) d

theorem Good.name {id} (v : Good n (Check.Ty.def_ id)) : Good n (Check.TypeName.def_ id) :=
  Good.allocated v

theorem Good.alias {e u} : Good n (Check.TypeName.alias e u) := trivial
theorem Good.formula {f fair cur} : Good n (Check.Callable.formula f fair cur) := trivial

theorem appendId {xs key i j} (ok : Ids n xs) (row : Good n (Check.Ty.def_ i)) :
    Ids n (xs.insert key (xs.getD key [] ++ [(i,j)])) := by
  intro k v hit a mem
  rw [Std.HashMap.get?_insert] at hit
  split at hit
  · cases hit
    rcases List.mem_append.mp mem with left | right
    · rw [Std.HashMap.getD_eq_getD_getElem?,← Std.HashMap.get?_eq_getElem?] at left
      cases h : xs.get? key with
      | none => rw [h] at left; contradiction
      | some vs => exact ok _ _ h a (by simpa only [h,Option.getD_some] using left)
    · cases List.mem_singleton.mp right; exact Good.allocated row
  · exact ok k v hit a mem

theorem push {d : Check.TypeDef} {k : Nat → M β}
    (val : Good n d) (rest : ∀ i m, n ≤ m → Good m (Check.Ty.def_ i) → Safe m (k i)) :
    Safe n (Check.pushType d >>= k) := by
  intro s h hs v t run
  obtain ⟨i,u,first,last⟩ := bindRun run
  cases first
  have le := Extent.trans h (Extent.grow (extent s))
  have old := newer (Extent.grow (extent s)) hs
  have start : State (extent s).push
      {s with types := s.types.push d, typeUnits := s.typeUnits.push s.cur} :=
    ⟨Good.arrayPush old.types (Bound.more le val),old.names,old.ctors,old.atoms,old.aliases,old.consts,
      old.callables,old.derived,old.body,old.self,old.subst,old.monoTypes,old.origin,old.pending,old.homes.push,old.entries.rows (.push (row := d)),
      old.tyAt,old.monoTy,old.patTy,old.monoPat,old.owned,old.getters⟩
  obtain ⟨large,post⟩ := rest _ _ le (Nominal.single (Nat.lt_succ_self _))
    (by simp only [extent,Array.size_push]; exact Extent.refl _)
    (by simp only [extent,Array.size_push]; exact start) last
  exact ⟨Extent.trans le large,post⟩

theorem Good.reverse {xs : List α} (h : Good n xs) : Good n xs.reverse :=
  fun _ i => h _ (List.mem_reverse.mp i)

theorem Good.filter {xs : List α} {f} (h : Good n xs) : Good n (xs.filter f) :=
  fun _ i => h _ (List.mem_filter.mp i).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
