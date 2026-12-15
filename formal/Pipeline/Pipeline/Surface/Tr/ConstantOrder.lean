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
