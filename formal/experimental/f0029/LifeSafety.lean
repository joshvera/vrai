import CohortLarge
import Pipeline.SymEval

/- Every Boolean map on the selected domain is a start. Use the domain as
an invariant, leaving all 16 values symbolic. The equations proved with
Pipeline's kernel_rfl relate the actual resolved program to its evaluation
on an arbitrary table. Production and search supply no premises. -/
namespace F0029.Cohort.Life
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def coords : List Int := [1,2,3,4]
def atCell (x y : Int) := Val.pair (.int x) (.int y)
def cells := coords.flatMap fun x => coords.map fun y => atCell x y
def bits := [Val.bool false,Val.bool true]
abbrev Table := List (Val × Val)

def Board (v : Val) : Prop :=
  ∃ es : Table, v = Val.map es ∧ mapDomain es = cells ∧ ∀ p ∈ es, p.2 ∈ bits

theorem collect_id (xs : List Val) :
    collect (fun v => ([v],false)) xs = (xs,false) := by
  induction xs <;> simp_all [collect,together]

-- Rewrite the collector before reduction can enumerate its argument.
theorem initial :
    grid.source.initial = (sortVals (mapsVals cells bits),false) := by
  rw [← collect_id]
  kernel_rfl

theorem starts_iff {v : Val} : grid.source.starts v ↔ Board v := by
  rw [Source.starts, initial, mem_sortVals, mem_mapsVals]
  rfl

-- The generated predicate only inspects keys. 'bounds' proves that the
-- same test with an empty receiver suffices for every table.
def inBounds (v : Val) : EvalRes :=
  match grid.source.checks with
  | [.all x _ p] => p.eval grid.source.size ((Source.bind (.map [])).extend x v)
  | _ => .err

theorem bounds (es : Table) :
    grid.source.observations (.map es) =
      [every inBounds (sortVals (canonSet (mapDomain es)))] := by kernel_rfl

theorem observed (es : Table) (hd : mapDomain es = cells) :
    grid.source.observations (.map es) = [.ok (.bool true)] := by
  rw [bounds,hd]
  decide +kernel

-- Extract the actual body of the tabulation. A changed action shape
-- must still prove next_eq and lives_eq to use this argument.
def lives (es : Table) (v : Val) : EvalRes :=
  match grid.source.plan.next with
  | .give (.tabulate x _ b) => b.eval grid.source.size ((Source.bind (.map es)).extend x v)
  | _ => .err

def wrap : Option Table → EvalRes
  | some ps => .ok (.map (sortEntries ps))
  | none => .err

theorem next_eq (es : Table) :
    grid.source.successors (.map es) =
      retR (wrap (rows (lives es) (canonSet (canonSet (mapDomain es))))) := by kernel_rfl

def steps : List Int := [-1,0,1]
def offsets : List Val := steps.flatMap fun x =>
  (steps.filter fun y => x != 0 || y != 0).map (atCell x)

def scoreSet : Option (List Val) → EvalRes
  | some vs => .ok (.set (canonSet vs))
  | none => .err

def scoreCount : EvalRes → EvalRes
  | .ok (.set vs) => .ok (.int ((canonSet vs).length : Int))
  | _ => .err

def asPair : Val → EvalRes
  | .pair (.int x) (.int y) => .ok (atCell x y)
  | _ => .err

def readBit (es : Table) (v : Val) := ofOpt (mapLookup es v)

-- Preserve the matching order in Term.eval, including the case where
-- a false bounds check suppresses a failing lookup.
def andR (a b : EvalRes) : EvalRes :=
  match a with
  | .ok (.bool false) => .ok (.bool false)
  | .ok (.bool true) => match b with | .ok (.bool v) => .ok (.bool v) | _ => .err
  | _ => .err

def orR (a b : EvalRes) : EvalRes :=
  match a with
  | .ok (.bool true) => .ok (.bool true)
  | .ok (.bool false) => match b with | .ok (.bool v) => .ok (.bool v) | _ => .err
  | _ => .err

def inside (x y : Val) : EvalRes :=
  let le := fun a b => notR (intR (fun i j => .ok (.bool (decide (i < j)))) (.ok b) (.ok a))
  andR (andR (andR (le (.int 1) x) (le x (.int 4))) (le (.int 1) y)) (le y (.int 4))

def probe (es : Table) (x y : Int) : Val → EvalRes
  | .pair (.int dx) (.int dy) =>
    bindR (Raw.literal (x+dx)) fun i =>
    bindR (Raw.literal (y+dy)) fun j =>
    andR (inside i j) (readBit es (.pair i j))
  | _ => .err

def result (es : Table) (v n : Val) : EvalRes :=
  let current := readBit es v
  let two := EvalRes.ok (.bool (decide (n = .int 2)))
  let three := EvalRes.ok (.bool (decide (n = .int 3)))
  orR (andR current (orR two three)) (andR (notR current) three)

-- Expose the checked additions, eager filtering of all eight offsets
-- and final Boolean rule without reducing the unknown map lookups.
theorem lives_eq (es : Table) (x y : Int) :
    lives es (atCell x y) =
      bindR (scoreCount (scoreSet (buildSet (probe es x y) asPair offsets)))
        (result es (atCell x y)) := by kernel_rfl

def Total (es : Table) := ∀ k ∈ cells, ∃ b, readBit es k = .ok (.bool b)

theorem total {es : Table} (hd : mapDomain es = cells) (hv : ∀ p ∈ es, p.2 ∈ bits) :
    Total es := by
  intro k hk
  rw [← hd] at hk
  obtain ⟨v,h⟩ := mem_mapDomain_iff.mp hk
  have hb : v ∈ bits := hv (k,v) (mapLookup_some_mem h)
  simp only [bits,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨false,by rw [readBit,h]; rfl⟩
  · exact ⟨true,by rw [readBit,h]; rfl⟩

-- This finite check depends only on cell coordinates, never on grid values.
def goodOffset (x y : Int) : Val → Bool
  | .pair (.int dx) (.int dy) =>
    let a := x+dx
    let b := y+dy
    decide (Raw.literal a = .ok (.int a) ∧ Raw.literal b = .ok (.int b) ∧
      inside (.int a) (.int b) = .ok (.bool (decide (atCell a b ∈ cells))))
  | _ => false

theorem geometry : ∀ x ∈ coords, ∀ y ∈ coords, ∀ d ∈ offsets, goodOffset x y d = true := by
  decide +kernel

theorem probe_ok {es : Table} (h : Total es) {x y : Int} {d : Val}
    (g : goodOffset x y d = true) :
    (∃ b, probe es x y d = .ok (.bool b)) ∧ asPair d = .ok d := by
  unfold goodOffset at g
  split at g
  · rename_i dx dy
    obtain ⟨hx,hy,hg⟩ := of_decide_eq_true g
    refine ⟨?_,rfl⟩
    simp only [probe,hx,hy,bindR,hg]
    by_cases hk : atCell (x+dx) (y+dy) ∈ cells
    · obtain ⟨b,hb⟩ := h _ hk
      rw [decide_eq_true hk]
      unfold atCell at hb
      exact ⟨b,by rw [hb]; rfl⟩
    · rw [decide_eq_false hk]
      exact ⟨false,rfl⟩
  · contradiction

theorem filtered {p f : Val → EvalRes} {xs : List Val}
    (ok : ∀ d ∈ xs, (∃ b, p d = .ok (.bool b)) ∧ f d = .ok d) :
    ∃ ys, buildSet p f xs = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons d ds ih =>
    obtain ⟨⟨b,hb⟩,hd⟩ := ok d List.mem_cons_self
    obtain ⟨ys,hy⟩ := ih (fun v hv => ok v (List.mem_cons_of_mem d hv))
    cases b <;> simp only [buildSet,hb,hd,hy] <;> exact ⟨_,rfl⟩

theorem result_ok {es : Table} (h : Total es) {k : Val} (hk : k ∈ cells) (n : Val) :
    ∃ b, result es k n = .ok (.bool b) := by
  obtain ⟨b,hb⟩ := h k hk
  unfold result
  rw [hb]
  cases b <;> cases decide (n = Val.int 2) <;> cases decide (n = Val.int 3) <;> exact ⟨_,rfl⟩

theorem lives_ok {es : Table} (h : Total es) {k : Val} (hk : k ∈ cells) :
    ∃ b, lives es k = .ok (.bool b) := by
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hk
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ys,he⟩ := filtered (fun d hd => probe_ok h (geometry x hx y hy d hd))
  rw [lives_eq,he]
  exact result_ok h hk _

theorem domain_insert (p : Val × Val) (ps : Table) :
    mapDomain (insertSortedEntry p ps) = insertSorted p.1 (mapDomain ps) := by
  induction ps with
  | nil => rfl
  | cons a xs ih =>
    simp only [insertSortedEntry, mapDomain, List.map_cons, insertSorted]
    split
    · rfl
    · exact congrArg (a.1 :: ·) ih

theorem domain_sort (ps : Table) : mapDomain (sortEntries ps) = sortVals (mapDomain ps) := by
  induction ps with
  | nil => rfl
  | cons a xs ih => rw [sortEntries,domain_insert,ih]; rfl

theorem rows_ok {f : Val → EvalRes} {ks : List Val}
    (ok : ∀ k ∈ ks, ∃ b, f k = .ok (.bool b)) :
    ∃ ps, rows f ks = some ps ∧ mapDomain ps = ks ∧ ∀ p ∈ ps, p.2 ∈ bits := by
  induction ks with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons k ks ih =>
    obtain ⟨b,hb⟩ := ok k List.mem_cons_self
    obtain ⟨ps,hp,hd,hv⟩ := ih (fun v h => ok v (List.mem_cons_of_mem k h))
    refine ⟨(k,.bool b) :: ps,by rw [rows,hb,hp],congrArg (k :: ·) hd,?_⟩
    intro p hm
    rcases List.mem_cons.mp hm with rfl | h
    · cases b <;> simp [bits]
    · exact hv _ h

theorem tick {v : Val} (h : Board v) :
    ∃ w, grid.source.successors v = ([w],false) ∧ Board w := by
  obtain ⟨es,rfl,hd,hv⟩ := h
  obtain ⟨ps,hp,dom,vals⟩ := rows_ok (fun _ hk => lives_ok (total hd hv) hk)
  have canon : canonSet cells = cells := by decide +kernel
  have sorted : sortVals cells = cells := by decide +kernel
  rw [next_eq,hd,canon,canon,hp]
  exact ⟨.map (sortEntries ps),rfl,_,rfl,by rw [domain_sort,dom,sorted],
    fun p h => vals p (mem_sortEntries.mp h)⟩

theorem reachable_iff {v : Val} :
    Reachable grid.source.starts grid.source.follows v ↔ Board v := by
  refine ⟨fun h => ?_,fun h => .init (starts_iff.mpr h)⟩
  induction h with
  | init h => exact starts_iff.mp h
  | step _ move ih =>
    rcases move with move | rfl
    · obtain ⟨w,hw,good⟩ := tick ih
      rw [Source.follows,hw,List.mem_singleton] at move
      exact move.symm ▸ good
    · exact ih

theorem source_safe : grid.source.safe := by
  have ha : grid.source.assumptions = [.ok (.bool true)] := by decide +kernel
  have start : Board (.map (cells.map fun k => (k,.bool false))) :=
    ⟨_,rfl,by decide +kernel,by decide +kernel⟩
  refine ⟨by simp [ha],by rw [initial],⟨_,starts_iff.mpr start⟩,?_⟩
  intro v reach
  have h := reachable_iff.mp reach
  obtain ⟨w,hw,_⟩ := tick h
  obtain ⟨es,rfl,hd,_⟩ := h
  simp [hw,observed es hd]

theorem life_safe :
    Prepared grid ["N"] ["n_is_natural"] [] 1 true ∧ Safe grid.model ∧ grid.source.safe :=
  ⟨grid_prepared,grid.safe_iff.mpr source_safe,source_safe⟩

#print axioms starts_iff
#print axioms tick
#print axioms reachable_iff
#print axioms life_safe
end F0029.Cohort.Life
