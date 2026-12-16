import Pipeline.Surface.Tr.Preservation.ModelChain
import Pipeline.Surface.Tr.Model

/-! Experimental #249. Read winners through the actual spec expander,
including the unit used for behavior resolution. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Extension
open _root_.Surface
open _root_.Surface.Check (modelKey St)

abbrev Settings := String → Option SExpr

def atKey (k : String) : Entry → Option SExpr
  | .set x e _ => if x.text == k then some e else none
  | _ => none

def direct (v : View) : Settings :=
  fun k => (v ("set " ++ k)).bind (atKey k)

variable {es : List Entry} {v : View} {st : St} {u : Nat} {q : Settings}

private theorem hit {e : Entry} {k : String} {x : SExpr} (h : atKey k e = some x) :
    modelKey e = "set " ++ k := by
  cases e <;> try contradiction
  rename_i id val sp
  simp only [atKey] at h
  split at h
  · rename_i eq
    rw [beq_iff_eq] at eq
    change "set " ++ id.text = _
    rw [eq]
  · contradiction

theorem settings (h : Represents es v) (k : String) : settingIn es k = direct v k := by
  change es.reverse.findSome? (atKey k) = _
  cases eq : es.reverse.findSome? (atKey k) with
  | some x =>
    obtain ⟨xs,e,ys,split,ok,_⟩ := List.findSome?_eq_some_iff.mp eq
    have mem : e ∈ es := List.mem_reverse.mp (by rw [split]; simp)
    unfold direct
    rw [← hit ok,h.sound _ mem]
    exact ok.symm
  | none =>
    unfold direct
    cases res : v ("set " ++ k) with
    | none => rfl
    | some e =>
      exact (List.findSome?_eq_none_iff.mp eq e
        (List.mem_reverse.mpr (h.complete _ _ res).1)).symm

/-- Action references are resolved in the winning spec's unit. The
state below is the one for the child, also for inherited bodies. -/
structure Readings (st : St) (q : Settings) (u : Nat) : Prop where
  expanded : ∃ es, entriesIn st = .ok (es,u) ∧ ∀ k, settingIn es k = q k
  active : q "init" ≠ none → stateless st = false

theorem Readings.setting (h : Readings st q u) (k : String) : Tr.setting st k = q k := by
  obtain ⟨es,ex,keys⟩ := h.expanded
  unfold Tr.setting entriesOf
  rw [ex]
  exact keys k

private theorem skip (step : Entry → List Entry × Nat → E (ForInStep (List Entry × Nat)))
    (other : ∀ e xs u, modelKey e ≠ "spec" →
      step e (xs,u) = .ok (.yield (e :: xs,u)))
    (xs ys acc : List Entry) (unit : Nat) (plain : "spec" ∉ xs.map modelKey) :
    forIn (xs ++ ys) (acc,unit) step = forIn ys (xs.reverse ++ acc,unit) step := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at plain
    rw [List.cons_append,List.forIn_cons,other x acc _ (Ne.symm plain.1),
      List.reverse_cons,List.append_assoc]
    exact ih _ plain.2

theorem plain (h : Represents st.model.entries v) (noneSpec : v "spec" = none) :
    Readings st (direct v) 0 := by
  constructor
  · refine ⟨_,?_,settings h⟩
    have no : "spec" ∉ st.model.entries.map modelKey := by
      intro yes
      obtain ⟨e,mem,eq⟩ := List.mem_map.mp yes
      have found := h.sound e mem
      rw [eq,noneSpec] at found
      contradiction
    unfold entriesIn
    dsimp only
    generalize stepEq : (fun (_ : Entry) (_ : List Entry × Nat) => _) = step
    have aux := skip step (by
      intro e xs u ne
      rw [← stepEq]
      cases e <;> first | rfl | exact False.elim (ne rfl)) _ [] [] 0 no
    simp only [List.append_nil,List.forIn_nil] at aux
    simp only [aux,Bind.bind,Except.bind,pure,Except.pure,List.reverse_reverse]
  · intro init
    rw [← settings h] at init
    unfold stateless
    apply (show ∀ x : Bool, x = true → (!x) = false from fun x hx => by rw [hx]; rfl)
    rw [List.any_eq_true]
    change st.model.entries.reverse.findSome? (atKey "init") ≠ none at init
    obtain ⟨x,ok⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr init)
    obtain ⟨xs,e,ys,eq,read,_⟩ := List.findSome?_eq_some_iff.mp ok
    refine ⟨e,List.mem_reverse.mp (by rw [eq]; simp),?_⟩
    cases e <;> try contradiction
    simp only [atKey] at read
    split at read
    · simp [*]
    · contradiction

/-- The single inherited spec supplies behavior in its own unit. Its
settings must be disjoint from explicit settings, as in ewd998.small_live. -/
def withSpec (v : View) (sp : SpecItem) : Settings :=
  fun k => (direct v k).or (settingIn sp.entries k)

private theorem appendSetting (xs ys : List Entry) (k : String) :
    settingIn (xs ++ ys) k = (settingIn ys k).or (settingIn xs k) := by
  simp only [settingIn,List.reverse_append,List.findSome?_append]

theorem inheritedSpec {xs ys : List Entry} {sp : SpecItem} {p : _root_.Surface.Path}
    {loc : Span} {after : St}
    (h : Represents st.model.entries v)
    (splitAt : st.model.entries = xs ++ .spec p loc :: ys)
    (single : "spec" ∉ (xs ++ ys).map modelKey)
    (found : (Check.findSpec p).run { st with cur := 0 } = .ok ((sp,u),after))
    (separate : ∀ k, direct v k = none ∨ settingIn sp.entries k = none) :
    Readings st (withSpec v sp) u := by
  constructor
  · refine ⟨xs ++ sp.entries ++ ys,?_,?_⟩
    · simp only [List.map_append,List.mem_append,not_or] at single
      unfold entriesIn
      rw [splitAt]
      dsimp only
      generalize stepEq : (fun (_ : Entry) (_ : List Entry × Nat) => _) = step
      have other : ∀ e acc j, modelKey e ≠ "spec" →
          step e (acc,j) = .ok (.yield (e :: acc,j)) := by
        intro e acc j ne
        rw [← stepEq]
        cases e <;> first | rfl | exact False.elim (ne rfl)
      have one : step (.spec p loc) (xs.reverse ++ [],0) =
          .ok (.yield (sp.entries.reverse ++ (xs.reverse ++ []),u)) := by
        rw [← stepEq]
        dsimp only
        rw [found]
        rfl
      rw [skip step other _ _ _ _ single.1,List.forIn_cons,one]
      have tail := skip step other ys [] (sp.entries.reverse ++ (xs.reverse ++ [])) u single.2
      simp only [List.append_nil,List.forIn_nil] at tail
      simp only [Bind.bind,Except.bind,List.append_nil,tail,pure,Except.pure,
        List.reverse_append,List.reverse_reverse]
    · intro k
      have read := settings h k
      have erase : settingIn (.spec p loc :: ys) k = settingIn ys k := by
        simp [settingIn,List.findSome?_append]
      rw [splitAt,appendSetting,erase] at read
      have sep := separate k
      unfold withSpec
      rw [appendSetting,appendSetting,← read]
      rw [← read] at sep
      generalize settingIn ys k = y, settingIn xs k = x, settingIn sp.entries k = z at sep ⊢
      cases y <;> cases x <;> cases z <;> first | rfl | simp at sep
  · intro _
    unfold stateless
    apply (show ∀ x : Bool, x = true → (!x) = false from fun x hx => by rw [hx]; rfl)
    rw [List.any_eq_true]
    exact ⟨.spec p loc,by rw [splitAt]; simp,rfl⟩

/-- The winning reference, its recorded name and the declaration all
agree. An action of the same spelling in another unit cannot stand in. -/
def Points (st : St) (q : Settings) (u : Nat) (k : String) (f : ResolvedFn) : Prop :=
  ∃ (p : _root_.Surface.Path) (sp : Span), q k = some (.mk (.path p) sp) ∧
    st.resAt.get? (u,p.span.lo,p.span.hi) = some (.fn f.2.2) ∧
    st.fnDefs.get? f.2.2 = some (f.1,f.2.1)

theorem Readings.actions {i n : ResolvedFn} (h : Readings st q u) (no : st.effects = [])
    (init : Points st q u "init" i) (next : Points st q u "next" n) :
    stateless st = false ∧ ∃ owner, behaviorOf st = .ok ⟨u,owner,i,n⟩ := by
  obtain ⟨p,sp,first,ri,fi⟩ := init
  obtain ⟨a,sa,last,rn,fn⟩ := next
  obtain ⟨es,ok,read⟩ := h.expanded
  refine ⟨h.active (by simp [first]),?_⟩
  simp only [behaviorOf,ok,Bind.bind,Except.bind,read,first,last,refPath,pure,Except.pure,
    ri,fi,rn,fn,no,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Extension
