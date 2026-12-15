import Surface.Check.Model

/-!
# Independent constant declarations (experimental F0019, #273)

The ordinary checker orders effective constants by a depth-first traversal.
For independent roots the pending stack empties after the finish marker.
We prove the scan rule on arbitrary declaration lists, then discharge its
local step premise for two families of checker inputs. These are equations
for the declaration pass only. They assume no successful run of the checker.
-/

namespace Pipeline.Surface.Tr.ConstantOrder
open _root_.Surface _root_.Surface.Check

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

abbrev Marks := Array (Option Bool)
abbrev Schedule := Marks × Array Nat

def finishRoot (a : Schedule) (j : Nat) : Schedule :=
  ((a.1.set! j (some false)).set! j (some true), a.2.push j)

/-- Given a fresh slot for each declaration and the effect of one visit,
the checker loop traverses the slots in declaration order. The single-visit
hypothesis must hold for arbitrary marks and previously accumulated order. -/
theorem independent (ds : List (String × ConstDef))
    (step : Nat → Schedule → Check.M (ForInStep Schedule))
    (marks : Marks) (order : Array Nat)
    (ready : ∀ j, j < ds.length → j < marks.size ∧ marks[j]! = none)
    (visit : ∀ j, j < ds.length → ∀ (m : Marks) (o : Array Nat),
      j < m.size → m[j]! = none →
      step j (m, o) = pure (.yield (finishRoot (m, o) j))) :
    forIn (List.range ds.length) (marks, order) step =
      pure ((List.range ds.length).foldl finishRoot (marks, order)) := by
  suffices scan : ∀ (xs : List Nat) (m : Marks) (o : Array Nat), xs.Nodup →
      (∀ j ∈ xs, j < ds.length ∧ j < m.size ∧ m[j]! = none) →
      forIn xs (m, o) step = pure (xs.foldl finishRoot (m, o)) by
    apply scan _ _ _ List.nodup_range
    intro j hj
    exact ⟨List.mem_range.mp hj, ready j (List.mem_range.mp hj)⟩
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons i rest ih =>
    intro m o hnd valid
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp hnd
    obtain ⟨here, later⟩ := List.forall_mem_cons.mp valid
    rw [List.forIn_cons, visit i here.1 m o here.2.1 here.2.2, pure_bind]
    let m' := (m.set! i (some false)).set! i (some true)
    have nextValid : ∀ j ∈ rest, j < ds.length ∧ j < m'.size ∧ m'[j]! = none := by
      intro j hj
      have ne : i ≠ j := by
        intro e
        subst j
        exact absent hj
      rw [show m' = (m.set! i (some false)).set! i (some true) from rfl,
        Array.size_set!, Array.size_set!, Array.getElem!_set!_ne _ i j _ ne,
        Array.getElem!_set!_ne _ i j _ ne]
      exact later j hj
    exact ih m' (o.push i) unique nextValid

-- Separate each state-preserving bind before reducing its value. No
-- continuation is evaluated to establish the preceding equation.
theorem runNext {α β : Type} (v : α) {s : St} {f : Check.M α} {k : α → Check.M β}
    {r : Except Check.Diag (β × St)} (left : f.run s = .ok (v, s))
    (right : (k v).run s = r) : (f >>= k).run s = r := by
  rw [StateT.run_bind, left]
  exact right

-- Expose one constructor with symbolic fuel, even in the dependency pass.
theorem literalNames (b : Bool) (sp : Span) : namesIn (.mk (.bool b) sp) = [] := by
  unfold namesIn
  generalize fuel : checkDepth = n
  cases n <;> rfl

def boolean (p : Span) : TypeExpr := .mk (.path ⟨[⟨"Bool", p⟩], p⟩ []) p

-- A declaration and its supplied literal need not live in the same unit.
structure Flag where
  key : String
  decl : ConstDef

-- The child declares two unbound flags. The use in the parent supplies both.
-- The bits and their source positions vary independently.
structure PairInput where
  left : Bool
  right : Bool
  first : Span
  second : Span

abbrev History := Std.HashMap (Nat × Nat × Nat) Check.Ty

def aItem : ConstItem := ⟨⟨"a", 6, 7⟩, boolean ⟨9, 13⟩, none, 0, 14⟩
def bItem : ConstItem := ⟨⟨"b", 21, 22⟩, boolean ⟨24, 28⟩, none, 15, 29⟩

def useFlags (i : PairInput) : UseItem :=
  ⟨⟨[], ⟨"cfg", 4, 7⟩, 4, 7⟩, none, .path,
    [.const ⟨"a", 16, 17⟩ (.mk (.bool i.left) i.first) ⟨10, 25⟩,
     .const ⟨"b", 32, 33⟩ (.mk (.bool i.right) i.second) ⟨26, 42⟩], 0, 44⟩

def start (i : PairInput) (old : History) : St :=
  {units := #[⟨⟨[.use (useFlags i), .model ⟨⟨"m", 51, 52⟩, none, [], 45, 55⟩]⟩,
                "main.spock", "", none, [("cfg", 1)]⟩,
              ⟨⟨[.const aItem, .const bItem]⟩,
                "cfg.spock", "cfg::", some (useFlags i, 0), []⟩]
   model := ⟨⟨"m", 51, 52⟩, ⟨45, 55⟩, []⟩
   record := true
   tyAt := old}

def leftFlag (i : PairInput) : Flag :=
  ⟨"cfg::" ++ "a", ⟨aItem, 1, some (.mk (.bool i.left) i.first), 0, false⟩⟩

def rightFlag (i : PairInput) : Flag :=
  ⟨"cfg::" ++ "b", ⟨bItem, 1, some (.mk (.bool i.right) i.second), 0, false⟩⟩

def table (i : PairInput) (old : History) : St :=
  let s := start i old
  let a := leftFlag i
  let b := rightFlag i
  {s with consts := (s.consts.insert a.key a.decl).insert b.key b.decl
          constOrder := [a.key, b.key]}

def pairDefs (i : PairInput) : List (String × ConstDef) :=
  [((leftFlag i).key, (leftFlag i).decl), ((rightFlag i).key, (rightFlag i).decl)]

/-- The parent supplies both constants declared in unit 1. The table
records unit 0 as the value source and preserves the qualified key order. -/
theorem importedPair (i : PairInput) (old : History) :
    (Check.declareConsts false).run (start i old) = .ok ((), table i old) := by
  unfold Check.declareConsts
  refine runNext (start i old) ?_ ?_
  · rfl
  refine runNext ([] : List (String × Expr)) ?_ ?_
  · rfl
  refine runNext (pairDefs i).toArray ?_ ?_
  · rfl
  refine runNext (#[[], []] : Array (List Nat)) ?_ ?_
  · simp only [Array.map, Array.mapM_eq_mapM_toList, pairDefs,
      List.mapM_cons, List.mapM_nil, leftFlag, rightFlag, Option.map_some, Option.getD_some,
      literalNames, Bool.false_eq_true, ↓reduceIte, pure_bind] <;> rfl
  refine runNext ((#[some true, some true], #[0, 1]) : Schedule) ?_ ?_
  · have init : (pairDefs i).toArray.map (fun _ => (none : Option Bool)) =
        #[none, none] := by
      simp only [Array.map, Array.mapM_eq_mapM_toList] <;> rfl
    dsimp (config := {failIfUnchanged := false}) only
    rw [init]
    -- Abstract the actual checker body. No second implementation of DFS.
    generalize body : (fun (_ : Nat) (_ : Schedule) => _) = step
    have ready : ∀ j, j < (pairDefs i).length →
        j < (#[none, none] : Marks).size ∧ (#[none, none] : Marks)[j]! = none := by
      intro j hj
      change j < 2 at hj
      have cases' : j = 0 ∨ j = 1 := by omega
      rcases cases' with rfl | rfl <;> exact ⟨by decide, rfl⟩
    have visit : ∀ j, j < (pairDefs i).length → ∀ (m : Marks) (o : Array Nat),
        j < m.size → m[j]! = none →
        step j (m, o) = pure (.yield (finishRoot (m, o) j)) := by
      intro j hj m o _ fresh
      have empty : (#[[], []] : Array (List Nat))[j]! = [] := by
        change j < 2 at hj
        have cases' : j = 0 ∨ j = 1 := by omega
        rcases cases' with rfl | rfl <;> rfl
      rw [← body]
      dsimp only
      erw [Std.Legacy.Range.forIn_eq_forIn_range']
      have ticks : ([:checkDepth] : Std.Legacy.Range).size = 99997 + 1 + 1 + 1 := by decide
      rw [ticks, List.range'_succ, List.range'_succ, List.range'_succ]
      -- Only head, finish marker and break are exposed.
      simp only [List.forIn_cons, pure_bind, Bool.false_eq_true, ↓reduceIte,
        fresh, empty, List.map_nil, List.append_nil, finishRoot] <;> rfl
    change (forIn (List.range (pairDefs i).length) (#[none, none], #[]) step).run _ = _
    rw [independent (pairDefs i) step _ _ ready visit] <;> rfl
  · simp only [← Array.forIn_toList] <;> rfl

/-- Swapping just the two order entries contradicts the checker result. -/
theorem rejectReversal (i : PairInput) (old : History) :
    (Check.declareConsts false).run (start i old) ≠
      .ok ((), {table i old with constOrder := [(rightFlag i).key, (leftFlag i).key]}) := by
  rw [importedPair]
  intro eq
  have same := (Prod.mk.inj (Except.ok.inj eq)).2
  have order := congrArg St.constOrder same
  exact (by decide : ["cfg::" ++ "a", "cfg::" ++ "b"] ≠ ["cfg::" ++ "b", "cfg::" ++ "a"]) order

-- A single root declaration receives its value from the selected model.
def modelStart (b : Bool) (sp : Span) (old : History) : St :=
  let entries : List ModelEntry := [.const ⟨"a", 31, 32⟩ (.mk (.bool b) sp) ⟨25, 40⟩]
  let model : ModelItem := ⟨⟨"m", 21, 22⟩, none, entries, 15, 42⟩
  {units := #[⟨⟨[.const aItem, .model model]⟩, "main.spock", "", none, []⟩]
   model := ⟨model.name, model.span, entries⟩
   record := true
   tyAt := old}

def modelDef (b : Bool) (sp : Span) : ConstDef :=
  ⟨aItem, 0, some (.mk (.bool b) sp), 0, true⟩

-- Keep the same qualification operation for the empty root prefix.
def rootKey : String := "" ++ aItem.name.text

def modelDefs (b : Bool) (sp : Span) : List (String × ConstDef) :=
  [(rootKey, modelDef b sp)]

def modelTable (b : Bool) (sp : Span) (old : History) : St :=
  let s := modelStart b sp old
  {s with consts := s.consts.insert rootKey (modelDef b sp), constOrder := [rootKey]}

/-- The model entry is the source of the root value. In particular the
declaration and value units coincide, and fromModel is true. -/
theorem modelBound (b : Bool) (sp : Span) (old : History) :
    (Check.declareConsts false).run (modelStart b sp old) = .ok ((), modelTable b sp old) := by
  unfold Check.declareConsts
  refine runNext (modelStart b sp old) ?_ ?_
  · rfl
  refine runNext ([("a", .mk (.bool b) sp)] : List (String × Expr)) ?_ ?_
  · rfl
  refine runNext (modelDefs b sp).toArray ?_ ?_
  · rfl
  refine runNext (#[[]] : Array (List Nat)) ?_ ?_
  · simp only [Array.map, Array.mapM_eq_mapM_toList, modelDefs, List.mapM_cons, List.mapM_nil,
      modelDef, Option.map_some, Option.getD_some, literalNames, Bool.false_eq_true,
      ↓reduceIte, pure_bind] <;> rfl
  refine runNext ((#[some true], #[0]) : Schedule) ?_ ?_
  · have init : (modelDefs b sp).toArray.map (fun _ => (none : Option Bool)) = #[none] := by
      simp only [Array.map, Array.mapM_eq_mapM_toList] <;> rfl
    dsimp (config := {failIfUnchanged := false}) only
    rw [init]
    generalize body : (fun (_ : Nat) (_ : Schedule) => _) = step
    have ready : ∀ j, j < (modelDefs b sp).length → j < (#[none] : Marks).size ∧
        (#[none] : Marks)[j]! = none := by
      intro j hj
      change j < 1 at hj
      have zero : j = 0 := by omega
      subst j
      exact ⟨by decide, rfl⟩
    have visit : ∀ j, j < (modelDefs b sp).length → ∀ (m : Marks) (o : Array Nat),
        j < m.size → m[j]! = none →
        step j (m, o) = pure (.yield (finishRoot (m, o) j)) := by
      intro j hj m o _ fresh
      have empty : (#[[]] : Array (List Nat))[j]! = [] := by
        change j < 1 at hj
        have zero : j = 0 := by omega
        subst j
        rfl
      rw [← body]
      dsimp only
      erw [Std.Legacy.Range.forIn_eq_forIn_range']
      have ticks : ([:checkDepth] : Std.Legacy.Range).size = 99997 + 1 + 1 + 1 := by decide
      rw [ticks, List.range'_succ, List.range'_succ, List.range'_succ]
      -- Only head, finish marker and break are exposed.
      simp only [List.forIn_cons, pure_bind, Bool.false_eq_true, ↓reduceIte,
        fresh, empty, List.map_nil, List.append_nil, finishRoot] <;> rfl
    change (forIn (List.range (modelDefs b sp).length) (#[none], #[]) step).run _ = _
    rw [independent (modelDefs b sp) step _ _ ready visit] <;> rfl
  · simp only [← Array.forIn_toList] <;> rfl

/-- Holding the key, value, units and order fixed cannot hide a lost model flag. -/
theorem rejectLostOrigin (b : Bool) (sp : Span) (old : History) :
    (Check.declareConsts false).run (modelStart b sp old) ≠
      .ok ((), {modelTable b sp old with
        consts := (modelStart b sp old).consts.insert rootKey {modelDef b sp with fromModel := false}}) := by
  rw [modelBound]
  intro eq
  have same := (Prod.mk.inj (Except.ok.inj eq)).2
  have entry := congrArg (fun s : St => s.consts[rootKey]?) same
  simp only [modelTable, Std.HashMap.getElem?_insert_self, Option.some.injEq] at entry
  exact (by decide : true ≠ false) (congrArg ConstDef.fromModel entry)

end Pipeline.Surface.Tr.ConstantOrder

namespace Pipeline.Surface.Tr.ConstantOrder
open _root_.Surface _root_.Surface.Check

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

-- The parent is marked active before its child. Only a completed slot
-- contributes an entry to the order.
def finishEdge (m : Marks) (o : Array Nat) (parent child : Nat) : Schedule :=
  let t := finishRoot (m.set! parent (some false), o) child
  (t.1.set! parent (some true), t.2.push parent)

/-- A completed suffix may repeat indices. No entry is appended again. -/
theorem skipDone (step : Nat → Schedule → Check.M (ForInStep Schedule))
    (a : Schedule) (xs : List Nat)
    (skip : ∀ j (s : Schedule), s.1[j]! = some true → step j s = pure (.yield s))
    (done : ∀ j ∈ xs, a.1[j]! = some true) :
    forIn xs a step = pure a := by
  induction xs with
  | nil => rfl
  | cons j rest ih =>
    obtain ⟨here, later⟩ := List.forall_mem_cons.mp done
    rw [List.forIn_cons, skip j a here, pure_bind]
    exact ih later

/-- A root with one fresh leaf dependency. The rest of the outer scan
can contain the two new slots or any slots already completed on entry.
The visit and skip rules are local equations for the checker body. -/
theorem edgeScan (step : Nat → Schedule → Check.M (ForInStep Schedule))
    (m : Marks) (o : Array Nat) (parent child : Nat) (xs : List Nat)
    (different : parent ≠ child) (hp : parent < m.size) (hc : child < m.size)
    (fp : m[parent]! = none) (fc : m[child]! = none)
    (covered : ∀ j ∈ xs, j = parent ∨ j = child ∨ m[j]! = some true)
    (visit : parent ≠ child → ∀ (ms : Marks) (os : Array Nat),
      ms[parent]! = none → ms[child]! = none →
      step parent (ms, os) = pure (.yield (finishEdge ms os parent child)))
    (skip : ∀ j (s : Schedule), s.1[j]! = some true → step j s = pure (.yield s)) :
    forIn (parent :: xs) (m, o) step = pure (finishEdge m o parent child) := by
  rw [List.forIn_cons, visit different m o fp fc, pure_bind]
  suffices allDone : ∀ j ∈ xs, (finishEdge m o parent child).1[j]! = some true by
    exact skipDone step _ xs skip allDone
  intro j hj
  dsimp only [finishEdge, finishRoot]
  by_cases p : parent = j
  · subst j
    apply Array.getElem!_set!_self
    simp only [Array.size_set!]
    exact hp
  rw [Array.getElem!_set!_ne _ parent j _ p]
  by_cases c : child = j
  · subst j
    apply Array.getElem!_set!_self
    simp only [Array.size_set!]
    exact hc
  rw [Array.getElem!_set!_ne _ child j _ c, Array.getElem!_set!_ne _ child j _ c,
    Array.getElem!_set!_ne _ parent j _ p]
  exact ((covered j hj).resolve_left (Ne.symm p)).resolve_left (Ne.symm c)

def bRef (p : Span) : Expr := .mk (.path ⟨[⟨"b", p⟩], p⟩) p

theorem referenceNames (p : Span) : namesIn (bRef p) = ["b"] := by
  unfold namesIn bRef
  generalize fuel : checkDepth = n
  cases n with
  | zero => exact False.elim ((by decide : checkDepth ≠ 0) fuel)
  | succ n =>
    change [pathText ⟨[⟨"b", p⟩], p⟩] = ["b"]
    simp [pathText]

-- Experimental name resolution splits the collected spelling before qualify.
theorem splitReference : "b".splitOn "::" = ["b"] := by
  change String.splitOnAux "b" "::" 0 0 0 [] = _
  have more : ¬ (0 : String.Pos.Raw).atEnd "b" = true := by decide
  have diff : ¬ ((0 : String.Pos.Raw).get "b" == (0 : String.Pos.Raw).get "::") = true := by decide
  have last : (((0 : String.Pos.Raw).unoffsetBy 0).next "b").atEnd "b" = true := by decide
  rw [String.splitOnAux, ite_eq_right more, ite_eq_right diff,
    String.splitOnAux, ite_eq_left last] <;> rfl

/-- A single segment cannot follow a module alias or select an impl method.
Its qualification is exactly prefixing in the current unit, as a checker
action, so the equality also rewrites inside the value-unit traversal. -/
theorem qualifySingle (x : Ident) (sp : Span) :
    Check.qualify ⟨[x], sp⟩ = Check.q x.text := by
  apply StateT.ext
  intro s
  cases h : s.cur <;>
    simp [Check.qualify, scopedPath, scopedPath.go, Check.q, Check.unit, h] <;> rfl

def dependentItem (p : Span) : ConstItem :=
  {aItem with value := some (bRef p), span := ⟨0, 17⟩}

def literalItem (v : Bool) (q : Span) : ConstItem :=
  {bItem with value := some (.mk (.bool v) q), span := ⟨18, 38⟩}

def edgeStart (v : Bool) (p q : Span) (old : History) : St :=
  let model : ModelItem := ⟨⟨"m", 45, 46⟩, none, [], 39, 50⟩
  {units := #[⟨⟨[.const (dependentItem p), .const (literalItem v q), .model model]⟩,
               "main.spock", "", none, []⟩]
   model := ⟨model.name, model.span, model.entries⟩
   record := true
   tyAt := old}

def childKey : String := "" ++ bItem.name.text
def parentDef (p : Span) : ConstDef :=
  ⟨dependentItem p, 0, some (bRef p), 0, false⟩
def childDef (v : Bool) (q : Span) : ConstDef :=
  ⟨literalItem v q, 0, some (.mk (.bool v) q), 0, false⟩
def edgeDefs (v : Bool) (p q : Span) : List (String × ConstDef) :=
  [(rootKey, parentDef p), (childKey, childDef v q)]

def edgeTable (v : Bool) (p q : Span) (old : History) : St :=
  let s := edgeStart v p q old
  {s with consts := (s.consts.insert childKey (childDef v q)).insert rootKey (parentDef p)
          constOrder := [childKey, rootKey]}

/-- a refers to the later b. The experimental declaration pass inserts
b and then a, leaving the second outer visit to b inert. -/
theorem dependencyFirst (v : Bool) (p q : Span) (old : History) :
    (Check.declareConsts true).run (edgeStart v p q old) =
      .ok ((), edgeTable v p q old) := by
  unfold Check.declareConsts
  refine runNext (edgeStart v p q old) ?_ ?_
  · rfl
  refine runNext ([] : List (String × Expr)) ?_ ?_
  · rfl
  refine runNext (edgeDefs v p q).toArray ?_ ?_
  · rfl
  refine runNext (#[[1], []] : Array (List Nat)) ?_ ?_
  · simp only [Array.map, Array.mapM_eq_mapM_toList, edgeDefs, List.mapM_cons,
      List.mapM_nil, parentDef, childDef, Option.map_some, Option.getD_some,
      literalNames, referenceNames, ↓reduceIte, splitReference, List.map_cons,
      List.map_nil, qualifySingle, pure_bind] <;> rfl
  refine runNext ((#[some true, some true], #[1, 0]) : Schedule) ?_ ?_
  · have init : (edgeDefs v p q).toArray.map (fun _ => (none : Option Bool)) =
        #[none, none] := by
      simp only [Array.map, Array.mapM_eq_mapM_toList] <;> rfl
    dsimp (config := {failIfUnchanged := false}) only
    rw [init]
    generalize body : (fun (_ : Nat) (_ : Schedule) => _) = step
    have visit : (0 : Nat) ≠ 1 → ∀ (m : Marks) (o : Array Nat),
        m[0]! = none → m[1]! = none →
        step 0 (m, o) = pure (.yield (finishEdge m o 0 1)) := by
      intro distinct m o fresh unseen
      have child : (m.set! 0 (some false))[1]! = none :=
        (Array.getElem!_set!_ne m 0 1 (some false) distinct).trans unseen
      have deps : (#[[1], []] : Array (List Nat))[0]! = [1] := rfl
      have leaf : (#[[1], []] : Array (List Nat))[1]! = [] := rfl
      rw [← body]
      dsimp only
      erw [Std.Legacy.Range.forIn_eq_forIn_range']
      have ticks : ([:checkDepth] : Std.Legacy.Range).size =
          99995 + 1 + 1 + 1 + 1 + 1 := by decide
      rw [ticks, List.range'_succ, List.range'_succ, List.range'_succ,
        List.range'_succ, List.range'_succ]
      simp only [List.forIn_cons, pure_bind, Bool.false_eq_true, ↓reduceIte,
        fresh, child, deps, leaf, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, finishEdge, finishRoot] <;> rfl
    have skip : ∀ j (s : Schedule), s.1[j]! = some true →
        step j s = pure (.yield s) := by
      rintro j ⟨m, o⟩ done
      change m[j]! = some true at done
      rw [← body]
      dsimp only
      erw [Std.Legacy.Range.forIn_eq_forIn_range']
      have ticks : ([:checkDepth] : Std.Legacy.Range).size = 99998 + 1 + 1 := by decide
      rw [ticks, List.range'_succ, List.range'_succ]
      simp only [List.forIn_cons, pure_bind, Bool.false_eq_true, ↓reduceIte, done] <;> rfl
    change (forIn [0, 1] (#[none, none], #[]) step).run _ = _
    have covered : ∀ j ∈ ([1] : List Nat), j = 0 ∨ j = 1 ∨
        (#[none, none] : Marks)[j]! = some true :=
      fun _ h => Or.inr (Or.inl (List.mem_singleton.mp h))
    rw [edgeScan step (#[none, none] : Marks) #[] 0 1 [1] (by decide)
      (by decide) (by decide) rfl rfl covered visit skip] <;> rfl
  · simp only [← Array.forIn_toList] <;> rfl

theorem rejectWrongOrder (v : Bool) (p q : Span) (old : History) (ks : List String)
    (wrong : ks ≠ [childKey, rootKey]) :
    (Check.declareConsts true).run (edgeStart v p q old) ≠
      .ok ((), {edgeTable v p q old with constOrder := ks}) := by
  rw [dependencyFirst]
  intro eq
  exact wrong (congrArg St.constOrder (Prod.mk.inj (Except.ok.inj eq)).2).symm

theorem orderControls (v : Bool) (p q : Span) (old : History) :
    let observed := (Check.declareConsts true).run (edgeStart v p q old)
    let t := edgeTable v p q old
    observed ≠ .ok ((), {t with constOrder := [rootKey, childKey]}) ∧
    observed ≠ .ok ((), {t with constOrder := [childKey, rootKey, childKey]}) ∧
    observed ≠ .ok ((), {t with constOrder := [rootKey]}) :=
  ⟨rejectWrongOrder v p q old [rootKey, childKey] (by decide),
    rejectWrongOrder v p q old [childKey, rootKey, childKey] (by decide),
    rejectWrongOrder v p q old [rootKey] (by decide)⟩

end Pipeline.Surface.Tr.ConstantOrder

namespace Pipeline.Surface.Tr.ConstantOrder
open _root_.Surface _root_.Surface.Check

/-!
A budget for each declaration bounds its entire expansion tree. Sharing
can only save ticks. Each outer visit starts a fresh clock, and the final
empty-stack check needs one tick. These premises are about the dependency
rows alone. No execution result is part of the budget.
-/

abbrev Rows := Nat → List Nat
abbrev Tasks := List (Nat × Bool)
abbrev ClockLoop := List Nat → Tasks → Schedule → Check.M (ForInStep Schedule)

def work (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | j :: js => w j + work w js

structure Budget (n : Nat) (deps : Rows) (w : Nat → Nat) : Prop where
  closed : ∀ j, j < n → ∀ k ∈ deps j, k < n
  pays : ∀ j, j < n → 2 + work w (deps j) ≤ w j

theorem memberWork (w : Nat → Nat) (xs : List Nat) (j : Nat) (h : j ∈ xs) :
    w j ≤ work w xs := by
  induction xs with
  | nil => cases h
  | cons k ks ih =>
    rw [work]
    rcases List.mem_cons.mp h with e | m
    · subst j
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih m) (Nat.le_add_left _ _)

/-- Each index occurs at most once. Every dependency belongs to the
strict prefix before the index that needs it. -/
structure Ordered (n : Nat) (deps : Rows) (o : List Nat) : Prop where
  unique : o.Nodup
  bound : ∀ j ∈ o, j < n
  earlier : ∀ j ∈ o, ∃ l r : List Nat, o = l ++ j :: r ∧ ∀ k ∈ deps j, k ∈ l

theorem appendOrdered {n : Nat} {deps : Rows} {o : List Nat} {j : Nat}
    (good : Ordered n deps o) (idx : j < n) (fresh : j ∉ o)
    (ready : ∀ k ∈ deps j, k ∈ o) : Ordered n deps (o ++ [j]) := by
  refine ⟨List.nodup_append.mpr ⟨good.unique, by simp, ?_⟩, ?_, ?_⟩
  · intro x hx y hy eq
    rw [eq, List.mem_singleton.mp hy] at hx
    exact fresh hx
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact good.bound x h
    · rw [List.mem_singleton.mp h]
      exact idx
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨l, r, e, pre⟩ := good.earlier x h
      exact ⟨l, r ++ [j], by rw [e, List.append_assoc, List.cons_append], pre⟩
    · have eq := List.mem_singleton.mp h
      subst x
      exact ⟨o, [], rfl, ready⟩

def activate (a : Schedule) (j : Nat) : Schedule := (a.1.set! j (some false), a.2)
def emitIndex (a : Schedule) (j : Nat) : Schedule := (a.1.set! j (some true), a.2.push j)
def requests (xs : List Nat) : Tasks := xs.map (fun j => (j, false))

/-- The local equations required of one DFS tick. They never require an
answer on empty fuel or on a back edge to an active declaration. -/
structure TickRules (deps : Rows) (run : ClockLoop) : Prop where
  stop : ∀ t ts a, run (t :: ts) [] a = pure (.yield a)
  skip : ∀ t ts j rest (a : Schedule), a.1[j]! = some true →
    run (t :: ts) ((j, false) :: rest) a = run ts rest a
  enter : ∀ t ts j rest (a : Schedule), a.1[j]! = none →
    run (t :: ts) ((j, false) :: rest) a =
      run ts (requests (deps j) ++ (j, true) :: rest) (activate a j)
  finish : ∀ t ts j rest a,
    run (t :: ts) ((j, true) :: rest) a = run ts rest (emitIndex a j)

structure Consistent (n : Nat) (deps : Rows) (a : Schedule) : Prop where
  size : a.1.size = n
  order : Ordered n deps a.2.toList
  marked : ∀ j, j < n → (a.1[j]! = some true ↔ j ∈ a.2.toList)

/-- An entire forest leaves the caller's active marks intact. -/
structure Advances (n : Nat) (deps : Rows) (a : Schedule) (xs : List Nat)
    (b : Schedule) : Prop where
  valid : Consistent n deps b
  keeps : ∀ i ∈ a.2.toList, i ∈ b.2.toList
  covers : ∀ i ∈ xs, i ∈ b.2.toList
  active : ∀ i, i < n → (b.1[i]! = some false ↔ a.1[i]! = some false)

variable {n : Nat} {deps : Rows} {w : Nat → Nat} {run : ClockLoop}
  {a b c : Schedule} {j : Nat} {xs : List Nat}

theorem activateValid (ok : Consistent n deps a) (idx : j < n) (fresh : a.1[j]! = none) :
    Consistent n deps (activate a j) := by
  have hj : j < a.1.size := ok.size.symm ▸ idx
  refine ⟨(Array.size_set! a.1 j (some false)).trans ok.size, ok.order, ?_⟩
  intro i hi
  change (a.1.set! j (some false))[i]! = some true ↔ i ∈ a.2.toList
  rw [← ok.marked i hi]
  by_cases eq : j = i
  · subst i
    rw [Array.getElem!_set!_self _ _ _ hj, fresh]
    simp
  · rw [Array.getElem!_set!_ne _ _ _ _ eq]

theorem finishValid (ok : Consistent n deps a) (idx : j < n) (fresh : a.1[j]! = none)
    (subtree : Advances n deps (activate a j) (deps j) b) :
    Advances n deps a [j] (emitIndex b j) := by
  have ha : j < a.1.size := ok.size.symm ▸ idx
  have hb : j < b.1.size := subtree.valid.size.symm ▸ idx
  have busy : b.1[j]! = some false :=
    (subtree.active j idx).mpr (Array.getElem!_set!_self a.1 j (some false) ha)
  have absent : j ∉ b.2.toList := by
    intro h
    have e := (subtree.valid.marked j idx).mpr h
    rw [busy] at e
    contradiction
  have out : (emitIndex b j).2.toList = b.2.toList ++ [j] := Array.toList_push
  refine ⟨⟨(Array.size_set! b.1 j (some true)).trans subtree.valid.size, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [out]
    exact appendOrdered subtree.valid.order idx absent subtree.covers
  · intro i hi
    rw [out, List.mem_append, List.mem_singleton, ← subtree.valid.marked i hi]
    change (b.1.set! j (some true))[i]! = some true ↔ _
    by_cases eq : j = i
    · subst i
      rw [Array.getElem!_set!_self _ _ _ hb]
      exact iff_of_true rfl (Or.inr rfl)
    · rw [Array.getElem!_set!_ne _ _ _ _ eq, or_iff_left (Ne.symm eq)]
  · intro i hi
    rw [out]
    exact List.mem_append_left _ (subtree.keeps i hi)
  · intro i hi
    rw [out]
    exact List.mem_append_right b.2.toList hi
  · intro i hi
    change (b.1.set! j (some true))[i]! = some false ↔ _
    by_cases eq : j = i
    · subst i
      rw [Array.getElem!_set!_self _ _ _ hb, fresh]
      simp
    · rw [Array.getElem!_set!_ne _ _ _ _ eq, subtree.active i hi]
      change (a.1.set! j (some false))[i]! = some false ↔ a.1[i]! = some false
      rw [Array.getElem!_set!_ne a.1 j i (some false) eq]

theorem advanceCons (first : Advances n deps a [j] b) (later : Advances n deps b xs c) :
    Advances n deps a (j :: xs) c := by
  refine ⟨later.valid, fun i h => later.keeps i (first.keeps i h), ?_,
    fun i hi => (later.active i hi).trans (first.active i hi)⟩
  exact List.forall_mem_cons.mpr
    ⟨later.keeps j (first.covers j List.mem_cons_self), later.covers⟩

/-- Remove just this forest from the front of any continuation, charging
at most the sum of its root budgets. A smaller budget bounds every recursive
child, while list induction handles siblings, including shared children. -/
theorem forest (budget : Budget n deps w) (rules : TickRules deps run) :
    ∀ height : Nat, ∀ (roots : List Nat) (s : Schedule) (ticks : List Nat),
      Consistent n deps s →
      (∀ i, i < n → w i < height → s.1[i]! ≠ some false) →
      (∀ i ∈ roots, i < n ∧ w i < height) →
      work w roots ≤ ticks.length →
      ∃ (t : Schedule) (rest : List Nat), Advances n deps s roots t ∧ ticks.length ≤ rest.length + work w roots ∧
        ∀ tail, run ticks (requests roots ++ tail) s = run rest tail t := by
  intro height
  induction height using Nat.strongRecOn with
  | ind height below =>
    intro roots
    induction roots with
    | nil =>
      intro s ticks good _ _ _
      exact ⟨s, ticks,
        ⟨good, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), fun _ _ => Iff.rfl⟩,
        Nat.le_refl _, fun _ => rfl⟩
    | cons k ks later =>
      intro s ticks good free valid fuel
      obtain ⟨⟨hk, low⟩, following⟩ := List.forall_mem_cons.mp valid
      have pay := budget.pays k hk
      rw [work] at fuel
      cases ticks with
      | nil => simp only [List.length_nil] at fuel; omega
      | cons tick ts =>
        rw [List.length_cons] at fuel
        have first : ∃ (t : Schedule) (rem : List Nat), Advances n deps s [k] t ∧
            ts.length + 1 ≤ rem.length + w k ∧
            ∀ tail, run (tick :: ts) ((k, false) :: tail) s = run rem tail t := by
          cases mark : s.1[k]! with
          | some flag =>
            cases flag with
            | false => exact False.elim (free k hk low mark)
            | true =>
              have seen := (good.marked k hk).mp mark
              refine ⟨s, ts, ⟨good, fun _ h => h, ?_, fun _ _ => Iff.rfl⟩, by omega,
                fun tail => rules.skip tick ts k tail s mark⟩
              intro i hi
              rw [List.mem_singleton.mp hi]
              exact seen
          | none =>
            have clean : ∀ i, i < n → w i < w k → (activate s k).1[i]! ≠ some false := by
              intro i hi lt
              have ne : k ≠ i := by intro e; subst i; exact Nat.lt_irrefl _ lt
              change (s.1.set! k (some false))[i]! ≠ some false
              rw [Array.getElem!_set!_ne _ _ _ _ ne]
              exact free i hi (Nat.lt_trans lt low)
            have smaller : ∀ i ∈ deps k, i < n ∧ w i < w k := by
              intro i hi
              have le := memberWork w (deps k) i hi
              exact ⟨budget.closed k hk i hi, by omega⟩
            obtain ⟨mid, left, kids, spent, walk⟩ :=
              below (w k) low (deps k) (activate s k) ts
                (activateValid good hk mark) clean smaller (by omega)
            cases left with
            | nil => simp only [List.length_nil] at spent; omega
            | cons u us =>
              rw [List.length_cons] at spent
              refine ⟨emitIndex mid k, us, finishValid good hk mark kids, by omega, ?_⟩
              intro tail
              rw [rules.enter tick ts k tail s mark, walk ((k, true) :: tail), rules.finish]
        obtain ⟨t, rem, one, spent, walk⟩ := first
        have clean : ∀ i, i < n → w i < height → t.1[i]! ≠ some false :=
          fun i hi lt h => free i hi lt ((one.active i hi).mp h)
        obtain ⟨out, left, others, cost, rest⟩ :=
          later t rem one.valid clean following (by omega)
        refine ⟨out, left, advanceCons one others, ?_, ?_⟩
        · rw [List.length_cons, work]
          omega
        · intro tail
          change run (tick :: ts) ((k, false) :: (requests ks ++ tail)) s = _
          rw [walk, rest]

/-- Every slot is visited. An experimental DFS with the local tick
equations and enough fuel per root yields a duplicate-free order covering
exactly the declaration indices, with all direct dependencies earlier. -/
theorem scheduleAll (budget : Budget n deps w) (rules : TickRules deps run)
    (ticks : List Nat) (room : ∀ i, i < n → w i < ticks.length)
    (m : Marks) (size : m.size = n) (blank : ∀ i, i < n → m[i]! = none) :
    ∃ result : Schedule,
      forIn (List.range n) (m, #[]) (fun i s => run ticks [(i, false)] s) = pure result ∧
      Ordered n deps result.2.toList ∧ (∀ i, i ∈ result.2.toList ↔ i < n) := by
  have scan : ∀ (roots : List Nat) (s : Schedule), Consistent n deps s →
      (∀ i, i < n → s.1[i]! ≠ some false) → (∀ i ∈ roots, i < n) →
      ∃ t : Schedule, forIn roots s (fun i a => run ticks [(i, false)] a) = pure t ∧
        Advances n deps s roots t := by
    intro roots
    induction roots with
    | nil =>
      intro s good _ _
      exact ⟨s, rfl,
        ⟨good, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), fun _ _ => Iff.rfl⟩⟩
    | cons k ks later =>
      intro s good clean valid
      obtain ⟨hk, following⟩ := List.forall_mem_cons.mp valid
      have slack := room k hk
      have once : ∀ i ∈ [k], i < n ∧ w i < ticks.length := by
        intro i hi
        have eq := List.mem_singleton.mp hi
        subst i
        exact ⟨hk, slack⟩
      have oneCost : work w [k] = w k := rfl
      obtain ⟨mid, left, first, cost, visit⟩ :=
        forest budget rules ticks.length [k] s ticks good (fun i hi _ => clean i hi)
          once (by rw [oneCost]; exact Nat.le_of_lt slack)
      rw [oneCost] at cost
      have result : run ticks [(k, false)] s = pure (.yield mid) := by
        cases left with
        | nil => simp only [List.length_nil] at cost; omega
        | cons u us => exact (visit []).trans (rules.stop u us mid)
      have still : ∀ i, i < n → mid.1[i]! ≠ some false :=
        fun i hi h => clean i hi ((first.active i hi).mp h)
      obtain ⟨t, done, progress⟩ := later mid first.valid still following
      refine ⟨t, ?_, advanceCons first progress⟩
      rw [List.forIn_cons, result, pure_bind]
      exact done
  have initial : Consistent n deps (m, #[]) := by
    refine ⟨size, ⟨List.nodup_nil, ?_, ?_⟩, ?_⟩
    · intro i hi
      cases hi
    · intro i hi
      cases hi
    · intro i hi
      change m[i]! = some true ↔ i ∈ ([] : List Nat)
      rw [blank i hi]
      simp
  have clean : ∀ i, i < n → m[i]! ≠ some false := by
    intro i hi
    rw [blank i hi]
    simp
  obtain ⟨t, outcome, all⟩ := scan (List.range n) (m, #[]) initial clean
    (fun _ h => List.mem_range.mp h)
  exact ⟨t, outcome, all.valid.order, fun i =>
    ⟨all.valid.order.bound i, fun hi => all.covers i (List.mem_range.mpr hi)⟩⟩

def declarationTicks : List Nat :=
  let r : Std.Legacy.Range := [:checkDepth]
  List.range' r.start r.size r.step

/-- Specialize to the declaration array, fresh marks, and the checker's
actual per-root range. The four local equations remain explicit. -/
theorem scheduleDeclarations (ds : Array (String × ConstDef)) (rows : Array (List Nat))
    (shape : rows.size = ds.size) (budget : Budget rows.size (fun i => rows[i]!) w)
    (rules : TickRules (fun i => rows[i]!) run)
    (room : ∀ i, i < ds.size → w i < checkDepth) :
    ∃ result : Schedule,
      forIn (List.range ds.size) (ds.map (fun _ => (none : Option Bool)), #[])
        (fun i s => run declarationTicks [(i, false)] s) = pure result ∧
      Ordered ds.size (fun i => rows[i]!) result.2.toList ∧
      (∀ i, i ∈ result.2.toList ↔ i < ds.size) := by
  have depth : declarationTicks.length = checkDepth := by
    change (List.range' 0 ([:checkDepth] : Std.Legacy.Range).size 1).length = _
    rw [List.length_range'] <;> rfl
  rw [shape] at budget
  refine scheduleAll budget rules declarationTicks (by rw [depth]; exact room)
    (ds.map (fun _ => (none : Option Bool))) Array.size_map ?_
  intro i hi
  have valid : i < (ds.map (fun _ => (none : Option Bool))).size := by
    rw [Array.size_map]
    exact hi
  exact (getElem!_pos (ds.map (fun _ => (none : Option Bool))) i valid).trans
    (Array.getElem_map (xs := ds) (i := i) (fun _ => (none : Option Bool)) valid)

/-- Arbitrarily many earlier declarations can share the last leaf. -/
theorem sharedLeaf (last : Nat) :
    Budget (last + 1) (fun i => if i = last then [] else [last])
      (fun i => if i = last then 2 else 4) := by
  constructor
  · intro i _ k hk
    by_cases e : i = last
    · simp [e] at hk
    · simp [e] at hk
      omega
  · intro i _
    by_cases e : i = last <;> simp [e, work]

theorem noMutualBudget (hj : j < n) (k : Nat) (jk : k ∈ deps j) (kj : j ∈ deps k) :
    ¬ Budget n deps w := by
  intro budget
  have hk := budget.closed j hj k jk
  have fj := budget.pays j hj
  have fk := budget.pays k hk
  have lj := memberWork w (deps j) k jk
  have lk := memberWork w (deps k) j kj
  omega

/-- Even one dependency needs at least four work ticks plus the stop.
This excludes a short budget, without claiming that the actual checker
must time out when sharing saves work. -/
theorem noShortClock (budget : Budget n deps w) (hj : j < n)
    (k : Nat) (jk : k ∈ deps j) : ¬ w j < 4 := by
  have fj := budget.pays j hj
  have fk := budget.pays k (budget.closed j hj k jk)
  have child := memberWork w (deps j) k jk
  omega

end Pipeline.Surface.Tr.ConstantOrder

namespace Pipeline.Surface.Tr.ConstantOrder
open _root_.Surface _root_.Surface.Check

/-!
# The experimental declaration pass

Each view below is indexed by the action it exposes. Its constructor
only accepts the corresponding bind or loop. This keeps the anonymous
checker bodies in the proof without a second implementation of the DFS.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

abbrev Overrides := List (String × Expr)
abbrev Defs := Array (String × ConstDef)
abbrev Edges := Array (List Nat)
abbrev Visit := Nat → Schedule → Check.M (ForInStep Schedule)

structure Stage (α : Type) (action : Check.M Unit) where
  read : Check.M α
  next : α → Check.M Unit
  split : action = (read >>= next)

def stage {α : Type} (x : Check.M α) (k : α → Check.M Unit) :
    Stage α (x >>= k) := ⟨x, k, rfl⟩

def initialStage : Stage St (Check.declareConsts true) := by
  unfold Check.declareConsts
  exact stage (get : Check.M St) _

def overrideStage (s : St) : Stage Overrides (initialStage.next s) := by
  dsimp only [initialStage, stage]
  exact stage (α := Overrides) _ _

def definitionStage (s : St) (g : Overrides) :
    Stage Defs ((overrideStage s).next g) := by
  dsimp only [overrideStage, stage]
  exact stage (α := Defs) _ _

def rowStage (s : St) (g : Overrides) (ds : Defs) :
    Stage Edges ((definitionStage s g).next ds) := by
  dsimp only [definitionStage, stage]
  exact stage (α := Edges) _ _

def scanStage (s : St) (g : Overrides) (ds : Defs) (rows : Edges) :
    Stage Schedule ((rowStage s g ds).next rows) := by
  dsimp only [rowStage, stage]
  exact stage (α := Schedule) _ _

abbrev outerScan (ds : Defs) (visit : Visit) : Check.M Schedule :=
  forIn (List.range ds.size) (ds.map (fun _ => (none : Option Bool)), #[]) visit

structure ScanView (ds : Defs) (action : Check.M Schedule) where
  visit : Visit
  eqn : action = outerScan ds visit

def asScan (ds : Defs) (v : Visit) : ScanView ds (outerScan ds v) := ⟨v, rfl⟩

def actualScan (s : St) (g : Overrides) (ds : Defs) (rows : Edges) :
    ScanView ds (scanStage s g ds rows).read := by
  dsimp only [scanStage, stage]
  exact asScan ds _

-- Lean threads the four variables in declaration order.
abbrev Frame := Marks × Array Nat × Tasks × Bool
abbrev Tick := Nat → Frame → Check.M (ForInStep Frame)
abbrev Resume := Frame → Check.M (ForInStep Schedule)

abbrev atRoot (tick : Tick) (resume : Resume) (i : Nat) (a : Schedule) :
    Check.M (ForInStep Schedule) :=
  forIn ([:checkDepth] : Std.Legacy.Range) (a.1, a.2, [(i, false)], false) tick >>= resume

structure BodyView (visit : Visit) where
  tick : Tick
  resume : Resume
  eqn : visit = atRoot tick resume

def asBody (tick : Tick) (resume : Resume) : BodyView (atRoot tick resume) :=
  ⟨tick, resume, rfl⟩

def actualBody (s : St) (g : Overrides) (ds : Defs) (rows : Edges) :
    BodyView (actualScan s g ds rows).visit := by
  dsimp only [actualScan, asScan]
  exact asBody _ _

/-- Expose arbitrary suffixes of the checker clock and arbitrary continuation
stacks, using the checker's own tick and post-loop continuation. -/
def drive (s : St) (g : Overrides) (ds : Defs) (rows : Edges) : ClockLoop :=
  fun ticks stack a =>
    let body := actualBody s g ds rows
    forIn ticks (a.1, a.2, stack, false) body.tick >>= body.resume

theorem realVisit (s : St) (g : Overrides) (ds : Defs) (rows : Edges) :
    (actualScan s g ds rows).visit =
      fun i a => drive s g ds rows declarationTicks [(i, false)] a := by
  rw [(actualBody s g ds rows).eqn]
  funext i a
  unfold atRoot
  erw [Std.Legacy.Range.forIn_eq_forIn_range'] <;> rfl

/-- Remove just one iteration under the final bind. The remaining ticks,
continuation, and checker state are arbitrary. -/
theorem yieldStep (tick : Tick) (resume : Resume) (t : Nat) (ts : List Nat)
    (a b : Frame) (step : tick t a = pure (.yield b)) (u : St) :
    (forIn (t :: ts) a tick >>= resume).run u =
      (forIn ts b tick >>= resume).run u := by
  simp only [List.forIn_cons, step, pure_bind]

theorem doneStep (tick : Tick) (resume : Resume) (t : Nat) (ts : List Nat)
    (a b : Frame) (step : tick t a = pure (.done b)) (u : St) :
    (forIn (t :: ts) a tick >>= resume).run u = (resume b).run u := by
  simp only [List.forIn_cons, step, pure_bind]

theorem realTicks (s : St) (g : Overrides) (ds : Defs) (rows : Edges) :
    TickRules (fun i => rows[i]!) (drive s g ds rows) := by
  let body := actualBody s g ds rows
  constructor
  · intro t ts a
    apply StateT.ext
    intro u
    exact doneStep body.tick body.resume t ts (a.1, a.2, [], false)
      (a.1, a.2, [], true) rfl u
  · intro t ts j rest a done
    have step : body.tick t (a.1, a.2, (j, false) :: rest, false) =
        pure (.yield (a.1, a.2, rest, false)) := by
      conv => lhs; fun; fun; whnf
      simp only [Bool.false_eq_true, ↓reduceIte, done]
    exact StateT.ext (yieldStep body.tick body.resume t ts _ _ step)
  · intro t ts j rest a fresh
    have step : body.tick t (a.1, a.2, (j, false) :: rest, false) =
        pure (.yield (a.1.set! j (some false), a.2,
          requests rows[j]! ++ (j, true) :: rest, false)) := by
      conv => lhs; fun; fun; whnf
      simp only [Bool.false_eq_true, ↓reduceIte, fresh, requests]
    exact StateT.ext (yieldStep body.tick body.resume t ts _ _ step)
  · intro t ts j rest a
    exact StateT.ext (yieldStep body.tick body.resume t ts
      (a.1, a.2, (j, true) :: rest, false)
      (a.1.set! j (some true), a.2.push j, rest, false) rfl)

/-- The actual anonymous outer loop, after the checker has bound its inputs.
No step equation or successful evaluation is a premise. -/
theorem realScan (s : St) (g : Overrides) (ds : Defs) (rows : Edges)
    (shape : rows.size = ds.size) (w : Nat → Nat)
    (budget : Budget rows.size (fun i => rows[i]!) w)
    (room : ∀ i, i < ds.size → w i < checkDepth) :
    ∃ result : Schedule, (scanStage s g ds rows).read = pure result ∧
      Ordered ds.size (fun i => rows[i]!) result.2.toList ∧
      (∀ i, i ∈ result.2.toList ↔ i < ds.size) := by
  rw [(actualScan s g ds rows).eqn, realVisit]
  exact scheduleDeclarations ds rows shape budget (realTicks s g ds rows) room

/-- Install one pair at its emitted declaration index. -/
def installAt (ds : Defs) (s : St) (i : Nat) : St :=
  {s with consts := s.consts.insert ds[i]!.1 ds[i]!.2,
          constOrder := s.constOrder ++ [ds[i]!.1]}

theorem installedKeys (ds : Defs) (is : List Nat) (u : St) :
    (is.foldl (installAt ds) u).constOrder = u.constOrder ++ is.map (fun i => ds[i]!.1) := by
  induction is generalizing u with
  | nil => exact (List.append_nil _).symm
  | cons i rest ih =>
    rw [List.foldl_cons, ih, List.map_cons]
    change (u.constOrder ++ [ds[i]!.1]) ++ _ = _
    rw [List.append_assoc] <;> rfl

/-- The last loop is the scan continuation itself. Retain the full
resulting state as well as the projection onto the ordered keys. -/
theorem installRun (s : St) (g : Overrides) (ds : Defs) (rows : Edges)
    (a : Schedule) (u : St) :
    ((scanStage s g ds rows).next a).run u =
      .ok ((), a.2.toList.foldl (installAt ds) u) := by
  let emit : Array Nat → Check.M Unit := fun order => do
    for i in order do
      let (k, d) := ds[i]!
      modify fun st => {st with consts := st.consts.insert k d, constOrder := st.constOrder ++ [k]}
  change (emit a.2).run u = _
  unfold emit
  rw [← Array.forIn_toList]
  generalize eq : (fun (_ : Nat) (_ : PUnit) => _) = step
  have single : ∀ i st, (step i ()).run st = .ok (.yield (), installAt ds st i) := by
    intro i st
    rw [← eq]
    dsimp only [installAt]
    cases h : ds[i]! with
    | mk key d => rfl
  have walk : ∀ (ids : List Nat) (st : St),
      (forIn ids () step).run st = .ok ((), ids.foldl (installAt ds) st) := by
    intro ids
    induction ids with
    | nil => intro st; rfl
    | cons i rest ih =>
      intro st
      rw [List.forIn_cons, StateT.run_bind, single]
      exact ih (installAt ds st i)
  first
  | exact walk a.2.toList u
  | rw [StateT.run_bind, walk] <;> rfl

/-- Discharge the initial state read before exposing any continuation. -/
theorem afterGet {action : Check.M Unit} (a : Stage St action)
    (reads : a.read = get) (s : St) :
    action.run s = (a.next s).run s := by
  refine (congrArg (fun x : Check.M Unit => x.run s) a.split).trans ?_
  rw [reads, StateT.run_bind, StateT.run_get, pure_bind]

def collectStages {action : Check.M Unit} (b : Stage Overrides action)
    (c : ∀ g, Stage Defs (b.next g))
    (d : ∀ g ds, Stage Edges ((c g).next ds)) : Check.M (Overrides × Defs × Edges) :=
  b.read >>= fun g => (c g).read >>= fun ds =>
    (d g ds).read >>= fun rows => pure (g, ds, rows)

/-- Reassociate the prefix with its continuation still abstract. Each
split is used once, independently of what follows the last read. -/
theorem joinStages {action : Check.M Unit} (b : Stage Overrides action)
    (c : ∀ g, Stage Defs (b.next g))
    (d : ∀ g ds, Stage Edges ((c g).next ds)) :
    action = (collectStages b c d >>= fun p => (d p.1 p.2.1).next p.2.2) := by
  refine b.split.trans ?_
  simp only [collectStages, bind_assoc, pure_bind]
  refine congrArg (fun k : Overrides → Check.M Unit => b.read >>= k) (funext fun g => ?_)
  refine (c g).split.trans ?_
  exact congrArg (fun k : Defs → Check.M Unit => (c g).read >>= k)
    (funext fun ds => (d g ds).split)

/-- The exact three input actions of declareConsts after its initial get. -/
def prepare (s : St) : Check.M (Overrides × Defs × Edges) :=
  collectStages (overrideStage s) (definitionStage s) (rowStage s)

theorem factor (s : St) :
    (Check.declareConsts true).run s =
      (prepare s >>= fun p => (rowStage s p.1 p.2.1).next p.2.2).run s :=
  (afterGet initialStage rfl s).trans
    (congrArg (fun x : Check.M Unit => x.run s)
      (joinStages (overrideStage s) (definitionStage s) (rowStage s)))

/-- An error in input collection propagates unchanged. Whenever collection
yields rows with a sufficient structural budget, the experimental checker
installs exactly the declarations in a dependency-first order. -/
theorem declareOrdered (s : St)
    (ranked : ∀ (g : Overrides) (ds : Defs) (rows : Edges) (u : St),
      (prepare s).run s = .ok ((g, ds, rows), u) →
      rows.size = ds.size ∧ ∃ w : Nat → Nat,
        Budget rows.size (fun i => rows[i]!) w ∧ ∀ i, i < ds.size → w i < checkDepth) :
    match (prepare s).run s with
    | .error d => (Check.declareConsts true).run s = .error d
    | .ok ((_, ds, rows), u) =>
      ∃ (ids : List Nat) (out : St), (Check.declareConsts true).run s = .ok ((), out) ∧
        Ordered ds.size (fun i => rows[i]!) ids ∧ (∀ i, i ∈ ids ↔ i < ds.size) ∧
        out = ids.foldl (installAt ds) u ∧
        out.constOrder = u.constOrder ++ ids.map (fun i => ds[i]!.1) := by
  have fact := factor s
  rw [StateT.run_bind] at fact
  cases h : (prepare s).run s with
  | error d =>
    rw [h] at fact
    exact fact
  | ok pair =>
    obtain ⟨⟨g, ds, rows⟩, u⟩ := pair
    rw [h] at fact
    obtain ⟨shape, w, budget, room⟩ := ranked g ds rows u h
    obtain ⟨a, scan, ordered, covers⟩ := realScan s g ds rows shape w budget room
    change (Check.declareConsts true).run s = ((rowStage s g ds).next rows).run u at fact
    rw [(scanStage s g ds rows).split, scan, pure_bind] at fact
    exact ⟨a.2.toList, _, fact.trans (installRun s g ds rows a u),
      ordered, covers, rfl, installedKeys ds a.2.toList u⟩

end Pipeline.Surface.Tr.ConstantOrder
