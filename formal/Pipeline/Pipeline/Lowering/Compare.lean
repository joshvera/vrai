import Pipeline.Lowering.Lift
import Pipeline.Lowering.Alias

/-!
# Spike: normalising and comparing the lifted model with `elabModel`'s

Unproved. Both sides go through the same normaliser:

1. binders renamed apart, and a `let x = y` of a variable dropped (`x` replaced by `y`);
2. every closed subterm that is not a literal of a base type evaluated (`evalM` in
   `elabCfg`) and written back as a literal, when it evaluates and its value has one;
3. `true` conjuncts and requirements dropped, nested `any` flattened, `let x = e; ret x`
   read as `ret e`;
4. binders renamed in order, so that two terms that differ only in names are equal.
-/

namespace Pipeline.Lowering.Spike

open TypedTLA (Val Var)

abbrev Ren := List (Var × TE)

def look (θ : Ren) (x : Var) : TE := (θ.lookup x).getD (.var x)

abbrev N := StateM Nat

def nm : N Var := modifyGet fun n => (s!"v{n}", n + 1)

mutual
/-- Steps 1 (and 4, run a second time): rename binders apart, drop variable aliases. -/
partial def ren (θ : Ren) : TE → N TE
  | .var x => pure (look θ x)
  | .letIn x e b => do
    let e' ← ren θ e
    match e' with
    | .var _ => ren ((x, e') :: θ) b
    | _ => do let y ← nm; return .letIn y e' (← ren ((x, .var y) :: θ) b)
  | .forallIn x d b => do let d ← ren θ d; let y ← nm; return .forallIn y d (← ren ((x, .var y) :: θ) b)
  | .existsIn x d b => do let d ← ren θ d; let y ← nm; return .existsIn y d (← ren ((x, .var y) :: θ) b)
  | .comp x d p b => do
    let d ← ren θ d; let y ← nm
    return .comp y d (← ren ((x, .var y) :: θ) p) (← ren ((x, .var y) :: θ) b)
  | .mapOf x d b => do let d ← ren θ d; let y ← nm; return .mapOf y d (← ren ((x, .var y) :: θ) b)
  | .choose x d p => do let d ← ren θ d; let y ← nm; return .choose y d (← ren ((x, .var y) :: θ) p)
  | .matchSum s x l y r => do
    let s ← ren θ s; let x' ← nm; let y' ← nm
    return .matchSum s x' (← ren ((x, .var x') :: θ) l) y' (← ren ((y, .var y') :: θ) r)
  | .letRec f x b e => do
    let f' ← nm; let x' ← nm
    return .letRec f' x' (← ren ((x, .var x') :: (f, .var f') :: θ) b) (← ren ((f, .var f') :: θ) e)
  | .call f a => do
    let f' := match look θ f with
      | .var g => g
      | _ => f
    return .call f' (← ren θ a)
  | .not e => .not <$> ren θ e
  | .and a b => return .and (← ren θ a) (← ren θ b)
  | .or a b => return .or (← ren θ a) (← ren θ b)
  | .imp a b => return .imp (← ren θ a) (← ren θ b)
  | .ite c a b => return .ite (← ren θ c) (← ren θ a) (← ren θ b)
  | .eq a b => return .eq (← ren θ a) (← ren θ b)
  | .add a b => return .add (← ren θ a) (← ren θ b)
  | .sub a b => return .sub (← ren θ a) (← ren θ b)
  | .mul a b => return .mul (← ren θ a) (← ren θ b)
  | .div a b => return .div (← ren θ a) (← ren θ b)
  | .mod a b => return .mod (← ren θ a) (← ren θ b)
  | .lt a b => return .lt (← ren θ a) (← ren θ b)
  | .le a b => return .le (← ren θ a) (← ren θ b)
  | .pair a b => return .pair (← ren θ a) (← ren θ b)
  | .fst e => .fst <$> ren θ e
  | .snd e => .snd <$> ren θ e
  | .inl e => .inl <$> ren θ e
  | .inr e => .inr <$> ren θ e
  | .setInsert a b => return .setInsert (← ren θ a) (← ren θ b)
  | .rangeSet a b => return .rangeSet (← ren θ a) (← ren θ b)
  | .mem a b => return .mem (← ren θ a) (← ren θ b)
  | .setUnion a b => return .setUnion (← ren θ a) (← ren θ b)
  | .setInter a b => return .setInter (← ren θ a) (← ren θ b)
  | .setDiff a b => return .setDiff (← ren θ a) (← ren θ b)
  | .mapIdx a b => return .mapIdx (← ren θ a) (← ren θ b)
  | .mapUpdate a b c => return .mapUpdate (← ren θ a) (← ren θ b) (← ren θ c)
  | .mapDom e => .mapDom <$> ren θ e
  | .seqSingle e => .seqSingle <$> ren θ e
  | .head e => .head <$> ren θ e
  | .tail e => .tail <$> ren θ e
  | .seqAppend a b => return .seqAppend (← ren θ a) (← ren θ b)
  | .seqLen e => .seqLen <$> ren θ e
  | .setCard e => .setCard <$> ren θ e
  | .bigUnion e => .bigUnion <$> ren θ e
  | .powerset e => .powerset <$> ren θ e
  | .setMaps a b => return .setMaps (← ren θ a) (← ren θ b)
  | .seqIdx a b => return .seqIdx (← ren θ a) (← ren θ b)
  | .seqSlice a b c => return .seqSlice (← ren θ a) (← ren θ b) (← ren θ c)
  | e => pure e
end

partial def renA (θ : Ren) : TA → N TA
  | .ret e => .ret <$> ren θ e
  | .letAct x e a => do
    let e' ← ren θ e
    match e' with
    | .var _ => renA ((x, e') :: θ) a
    | _ => do let y ← nm; return .letAct y e' (← renA ((x, .var y) :: θ) a)
  | .req c a => return .req (← ren θ c) (← renA θ a)
  | .any bs => .any <$> bs.mapM (renA θ)
  | .oneOf x d a => do let d ← ren θ d; let y ← nm; return .oneOf y d (← renA ((x, .var y) :: θ) a)

/-- A literal of a base type, left as it is. -/
def atomic : TE → Bool
  | .boolLit _ | .intLit _ | .atomLit _ | .var _ => true
  | _ => false

/-- The immediate subterms, rebuilt by `f`. -/
partial def mapSub (f : TE → TE) : TE → TE
  | .not e => .not (f e)
  | .and a b => .and (f a) (f b)
  | .or a b => .or (f a) (f b)
  | .imp a b => .imp (f a) (f b)
  | .ite c a b => .ite (f c) (f a) (f b)
  | .eq a b => .eq (f a) (f b)
  | .add a b => .add (f a) (f b)
  | .sub a b => .sub (f a) (f b)
  | .mul a b => .mul (f a) (f b)
  | .div a b => .div (f a) (f b)
  | .mod a b => .mod (f a) (f b)
  | .lt a b => .lt (f a) (f b)
  | .le a b => .le (f a) (f b)
  | .letIn x a b => .letIn x (f a) (f b)
  | .pair a b => .pair (f a) (f b)
  | .fst e => .fst (f e)
  | .snd e => .snd (f e)
  | .inl e => .inl (f e)
  | .inr e => .inr (f e)
  | .matchSum s x l y r => .matchSum (f s) x (f l) y (f r)
  | .setInsert a b => .setInsert (f a) (f b)
  | .rangeSet a b => .rangeSet (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .setUnion a b => .setUnion (f a) (f b)
  | .setInter a b => .setInter (f a) (f b)
  | .setDiff a b => .setDiff (f a) (f b)
  | .mapIdx a b => .mapIdx (f a) (f b)
  | .mapUpdate a b c => .mapUpdate (f a) (f b) (f c)
  | .mapDom e => .mapDom (f e)
  | .seqSingle e => .seqSingle (f e)
  | .head e => .head (f e)
  | .tail e => .tail (f e)
  | .seqAppend a b => .seqAppend (f a) (f b)
  | .seqLen e => .seqLen (f e)
  | .setCard e => .setCard (f e)
  | .bigUnion e => .bigUnion (f e)
  | .powerset e => .powerset (f e)
  | .setMaps a b => .setMaps (f a) (f b)
  | .seqIdx a b => .seqIdx (f a) (f b)
  | .seqSlice a b c => .seqSlice (f a) (f b) (f c)
  | .forallIn x d b => .forallIn x (f d) (f b)
  | .existsIn x d b => .existsIn x (f d) (f b)
  | .comp x d p b => .comp x (f d) (f p) (f b)
  | .mapOf x d b => .mapOf x (f d) (f b)
  | .choose x d p => .choose x (f d) (f p)
  | .call g a => .call g (f a)
  | .letRec g x b e => .letRec g x (f b) (f e)
  | e => e

/-- Step 2 and 3 on expressions. -/
partial def fold (e : TE) : TE :=
  if !atomic e && (Pipeline.free e).isEmpty then
    match TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) e with
    | .ok v => match quoteV v with
      | some l => l
      | none => simp (mapSub fold e)
    | .err => simp (mapSub fold e)
  else simp (mapSub fold e)
where
  simp : TE → TE
    | .and (.boolLit true) b => b
    | .and a (.boolLit true) => a
    | .letIn x a (.var y) => if x == y then a else .letIn x a (.var y)
    | e => e

partial def foldA : TA → TA
  | .ret e => .ret (fold e)
  | .letAct x e a =>
    match foldA a with
    | .ret (.var y) => if x == y then .ret (fold e) else .letAct x (fold e) (.ret (.var y))
    | a => .letAct x (fold e) a
  | .req c a =>
    match fold c, foldA a with
    | .boolLit true, a => a
    | c, a => .req c a
  | .any bs =>
    let bs := (bs.map foldA).flatMap fun
      | .any cs => cs
      | b => [b]
    match bs with
    | [b] => b
    | bs => .any bs
  | .oneOf x d a => .oneOf x (fold d) (foldA a)

def normE (e : TE) : TE :=
  let e := ((ren [] e).run 0).1
  ((ren [] (fold e)).run 0).1

def normA (a : TA) : TA :=
  let a := ((renA [] a).run 0).1
  ((renA [] (foldA a)).run 0).1

partial def eqA : TA → TA → Bool
  | .ret a, .ret b => a == b
  | .letAct x e a, .letAct y f b => x == y && e == f && eqA a b
  | .req c a, .req d b => c == d && eqA a b
  | .any as, .any bs => as.length == bs.length && (as.zip bs).all fun (a, b) => eqA a b
  | .oneOf x d a, .oneOf y e b => x == y && d == e && eqA a b
  | _, _ => false

/-- The first place two strings differ, with some context. -/
def firstDiff (a b : String) (w : Nat := 120) : String :=
  let i := ((a.toList.zip b.toList).takeWhile fun (x, y) => x == y).length
  let from_ := i - min i 40
  s!"lifted: …{(a.drop from_).take w}…\n      elab: …{(b.drop from_).take w}…"

structure Part where
  name : String
  ok : Bool
  diff : String := ""

def partE (name : String) (lifted elabd : TE) : Part :=
  let (a, b) := (normE lifted, normE elabd)
  if a == b then { name, ok := true } else { name, ok := false, diff := firstDiff (showE a) (showE b) }

/-- With the experimental flag, compare the raw actions using the defined variables
in scope. The spike's usual normalizer would already have dropped undefined aliases. -/
def partA (name : String) (lifted elabd : TA)
    (experimentalAliases : Option (List Var) := none) : Part :=
  let (a, b, ok) := match experimentalAliases with
    | some D => (lifted, elabd, Alias.aeqRight Pipeline.Surface.elabCfg D lifted elabd)
    | none =>
      let (a, b) := (normA lifted, normA elabd)
      (a, b, eqA a b)
  if ok then { name, ok := true } else { name, ok := false, diff := firstDiff (showA a) (showA b) }

/-- The opt-in action result alone, with no assertion about the spike's lift. -/
theorem partA_alias_sound {name : String} {D : List Var} {a b : TA} {ρ : TypedTLA.ValEnv}
    (h : (partA name a b (some D)).ok = true) (hD : ∀ z ∈ D, ρ z ≠ none) :
    TypedTLA.evalActionM Pipeline.Surface.elabCfg ρ a =
      TypedTLA.evalActionM Pipeline.Surface.elabCfg ρ b := by
  apply Alias.aeqRight_sound _ hD
  unfold partA at h
  dsimp only at h
  split at h
  · assumption
  · cases h

def partL (name : String) (lifted elabd : List TE) : List Part :=
  if lifted.length != elabd.length then
    [{ name, ok := false, diff := s!"{lifted.length} lifted, {elabd.length} elaborated" }]
  else (lifted.zip elabd).zipIdx.map fun ((a, b), i) => partE s!"{name}[{i}]" a b

/-- Function `f` of `params` named parameters, lifted. -/
def liftFn (c : LCx) (f : SpockIR.FnId) (params : List Var) : L TE := do
  let some fn := c.prog.fns[f]? | fail s!"lift: no function {f}"
  let σ := (params.zip (List.range params.length)).foldl (fun σ (x, i) => Frame.put σ i (.var x))
    (Array.replicate fn.locals.length none)
  liftE c σ fn.body

/-- The lifted model's parts against a front end's model, in the order of `Model`'s fields. -/
def compareModel (P : SpockIR.Program) (r : Pipeline.Surface.Meaning)
    (experimentalAliases : Bool := false) : Except String (List Part) := do
  let ctx ← match SpockIR.Ctx.load P with
    | .ok c => pure c
    | .error e => throw s!"constants: {e.msg}"
  let c : LCx := { prog := P, ctx }
  let M := r.model
  let run {α : Type} (m : L α) : Except String α := (m.run' 0)
  let m := P.model
  let assumes ← run (m.assumptions.mapM fun f => liftFn c f [])
  let init ← run (liftCall c #[] m.init [] .ret)
  let next ← run (do
    let some act := P.actions[m.next]? | fail "no next"
    let σ := Frame.put (Array.replicate act.locals.length none) 0 (.var "self")
    liftS c σ .ret act.body)
  let invs ← run (m.invariants.mapM fun f => liftFn c f ["self"])
  let typed := r.invNames.head? == some Pipeline.Surface.typesName
  let elabInvs := if typed then M.invs.drop 1 else M.invs
  let cons ← run (m.constraints.mapM fun f => liftFn c f ["self"])
  let scons ← run (m.stepConstraints.mapM fun f => liftFn c f ["self", "next"])
  -- Refinement steps (`refines … via …`) are `elabRefine`'s, not `elabModel`'s.
  let sprops ← run (P.ownStepProps.mapM fun f => liftFn c f ["self", "next"])
  let stateTy := (P.tys.toList.findIdx? fun t => match t with
    | .defn d => d == P.state
    | _ => false).getD 0
  let tyOk ← run (tyOkIR c 0 stateTy (.var "self"))
  let types : List Part := match tyOk, typed, M.invs.head? with
    | none, false, _ => []
    | some l, true, some e => [partE "types" l e]
    | _, _, _ => [{ name := "types", ok := false, diff := s!"declared types: lifted {tyOk.isSome}, elab {typed}" }]
  let deadlock : Part := { name := "deadlock", ok := m.deadlock == M.deadlock,
                           diff := s!"{m.deadlock} vs {M.deadlock}" }
  let scope (vars : List Var) := if experimentalAliases then some vars else none
  return partL "assumes" assumes M.assumes ++
    [partA "init" init M.init (scope []), partA "next" next M.next (scope ["self"])] ++
    partL "invs" invs elabInvs ++ partL "constraints" cons M.constraints ++
    partL "stepConstraints" scons M.stepConstraints ++ partL "stepProps" sprops M.stepProps ++
    [deadlock] ++ types


end Pipeline.Lowering.Spike
