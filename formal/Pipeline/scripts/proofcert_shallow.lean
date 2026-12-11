import Pipeline.Surface.Elab
import Pipeline.Shallow.InitGen
import Pipeline.Shallow.Write
import Pipeline.Surface.Rankings
import Pipeline.Surface.Gen.Ewd998
import Pipeline.Surface.Gen.AsyncTerminationDetection
import Pipeline.Surface.Gen.LockHs
import Pipeline.Surface.Gen.Lock
import Pipeline.Surface.Gen.Peterson
open Pipeline Pipeline.Surface Pipeline.Shallow TypedTLA

/-! Writes the proof that a model is safe under its constraint, by its `inductive` invariant
(F0017 M2b), as three Lean modules in a directory:

* `Model.lean`: the model `elab` makes, one definition for each part (`Pipeline/Shallow/Write`).
* `Shallow.lean`: its shallow model (`Pipeline/Shallow/Gen`): `St`, `enc`, the
  constraint `C` (conjuncts `C0`, …), `Small`, the `inductive` list `Ind` (`Ind0`, …),
  `I := Small ∧ Ind`, the invariants `H` (`H0`, …), `succs`, and the facts about the ranges and
  map updates that evaluation meets.
* `Safe.lean`: the equations, the verification conditions, the proof about the initial
  states by `init`'s choices (`Pipeline/Shallow/InitGen`), the `ShallowCert` and the theorem
  `ElabSafeC`. Every proof is one of a few tactics; nothing in it is specific to the model.

None of it is trusted: the kernel checks that `Model.lean` is what `elab` gives and that the
model evaluates to `Shallow.lean`'s terms.

    lake env lean --run scripts/proofcert_shallow.lean ewd998 four Pipeline/Proofs/Gen/Ewd998Four
-/

/-- The bound `Small` puts on every integer field: a product of two such fields, and a sum of
a few, stays within 64 bits. -/
def smallBound : Int := 2 ^ 31

/-- The syntax trees the generator knows: the file's name, the tree's module and definition. -/
def files : List (String × String × String × File) :=
  [("ewd998", "Pipeline.Surface.Gen.Ewd998", "Gen.ewd998", Gen.ewd998),
   ("async_termination_detection", "Pipeline.Surface.Gen.AsyncTerminationDetection",
     "Gen.asyncTerminationDetection", Gen.asyncTerminationDetection),
   ("lock_hs", "Pipeline.Surface.Gen.LockHs", "Gen.lockHs", Gen.lockHs),
   ("lock", "Pipeline.Surface.Gen.Lock", "Gen.lock", Gen.lock),
   ("peterson", "Pipeline.Surface.Gen.Peterson", "Gen.peterson", Gen.peterson)]

/-- The files each file uses, by name. -/
def depsOf : String → List String
  | "ewd998" => ["async_termination_detection"]
  | "lock_hs" => ["lock", "peterson"]
  | "peterson" => ["lock"]
  | _ => []

/-- A structure literal of the fields. -/
def stLit (as : List (String × String)) : String :=
  "{ " ++ ", ".intercalate (as.map fun (n, v) => s!"{n} := {v}") ++ " }"

/-- Successors under their guards, as the evaluator nests them: consecutive successors under the
same outermost guard share one conditional, and consecutive unguarded ones one list. -/
partial def listSrc (x : String) (items : List (List T × String)) : String :=
  match pieces items with
  | [] => "[]"
  | ps => " ++\n  ".intercalate ps
where
  pieces : List (List T × String) → List String
    | [] => []
    | ([], st) :: rest =>
      let sts := st :: (rest.takeWhile (·.1.isEmpty)).map (·.2)
      s!"[{", ".intercalate sts}]" :: pieces (rest.dropWhile (·.1.isEmpty))
    | (g :: gs, st) :: rest =>
      let same := rest.takeWhile fun (hs, _) => hs.head? == some g
      let inner := (gs, st) :: same.map fun (hs, s) => (hs.tail, s)
      s!"(if {T.prop x g} then {listSrc x inner} else [])" ::
        pieces (rest.dropWhile fun (hs, _) => hs.head? == some g)

/-- A predicate of the state is decidable. -/
def decInst (n : String) : String :=
  s!"instance (x : St) : Decidable ({n} x) := by unfold {n}; infer_instance\n"

/-- Named conjuncts `P0`, `P1`, … and their conjunction `P`. -/
def conjDefs (name doc : String) (ts : List T) : String :=
  let parts := (List.range ts.length).map fun i => s!"{name}{i}"
  String.join ((parts.zip ts).map fun (n, t) =>
    s!"def {n} (x : St) : Prop := {T.prop "x" t}\n" ++ decInst n) ++
  s!"/-- {doc} -/\ndef {name} (x : St) : Prop := " ++
    (if parts.isEmpty then "True" else " ∧ ".intercalate (parts.map (s!"{·} x"))) ++ "\n" ++
    decInst name ++ "\n"



/-- The integers `lo..hi`. -/
def ints (lo hi : Int) : List Int := (List.range (hi - lo + 1).toNat).map fun (i : Nat) => lo + (i : Int)

def valList (ns : List Int) : String :=
  "[" ++ ", ".intercalate (ns.map fun n => s!".int {T.intLit n}") ++ "]"

/-- The ranges evaluation can meet: the literal ones, and each one whose bounds are terms at
every value of the fields they mention. -/
def rangeFacts (bs : Bounds) (f : Facts) : List (Int × Int) :=
  let sym := f.symRanges.flatMap fun (lo, hi) =>
    match interval bs lo, interval bs hi with
    | some (l, l'), some (h, h') => (ints l l').flatMap fun a => (ints h h').map fun b => (a, b)
    | _, _ => []
  (f.ranges ++ sym).eraseDups

/-- `makeRangeSet`, `sortVals` and `canonSet` of each range, by `decide`. -/
def rangeLemmas (rs : List (Int × Int)) : List (String × String) :=
  rs.flatMap fun (l, h) =>
    let nm := s!"{l}_{h}".replace "-" "m"
    let vs := valList (ints l h)
    [(s!"range_{nm}",
      s!"theorem range_{nm} : makeRangeSet {T.intLit l} {T.intLit h} = {vs} := by decide\n"),
     (s!"sorted_{nm}", s!"theorem sorted_{nm} : sortVals {vs} = {vs} := by decide\n"),
     (s!"canon_{nm}", s!"theorem canon_{nm} : canonSet {vs} = {vs} := by decide\n")]

/-- The maps of a layout, by their keys. -/
partial def mapsOf : Lay → List (List Val)
  | .map es => es.map (·.1) :: es.flatMap (mapsOf ·.2)
  | .pair a b => mapsOf a ++ mapsOf b
  | .sum _ l r => (l.map mapsOf).getD [] ++ (r.map mapsOf).getD []
  | _ => []

/-- An update of a map with these keys, at each key; and the order of a map comprehension's
entries. -/
def updateLemmas (keyss : List (List Val)) : List (String × String) :=
  let keyss := keyss.foldl (fun acc ks =>
    if acc.any fun ks' => ks'.length == ks.length && (ks'.zip ks).all fun (a, b) => decide (a = b)
    then acc else acc ++ [ks]) []
  (keyss.zip (List.range keyss.length)).flatMap fun (keys, m) =>
    let n := keys.length
    let ix := List.range n
    let es (w : Nat → String) : String :=
      "[" ++ ", ".intercalate ((keys.zip ix).map fun (k, i) => s!"({reprStr k}, {w i})") ++ "]"
    (s!"entries_{m}",
     s!"theorem entries_{m} ({" ".intercalate (ix.map (s!"v{·}"))} : Val) :\n" ++
     s!"    sortEntries {es (s!"v{·}")} = {es (s!"v{·}")} := by\n" ++
     "  simp [sortEntries, insertSortedEntry, Val.lt, Val.cmp, compare, compareOfLessAndEq]\n") ::
    (keys.zip ix).map fun (k, i) =>
      (s!"update_{m}_{i}",
       s!"theorem update_{m}_{i} ({" ".intercalate (ix.map (s!"v{·}"))} v : Val) :\n" ++
       s!"    updateMapEntries {es (s!"v{·}")} ({reprStr k}) v =\n" ++
       s!"      {es fun j => if j == i then "v" else s!"v{j}"} := by\n" ++
       "  simp [updateMapEntries, sortEntries, insertSortedEntry, Val.lt, Val.cmp, compare,\n" ++
       "    compareOfLessAndEq]\n")

/-- `[p0, p1, …]`. -/
def names (p : String) (n : Nat) : List String := (List.range n).map (s!"{p}{·}")

structure Gen3 where
  model : String
  shallow : String
  safe : String
  /-- The proof of the model's `leads_to` property, if it has one and a ranking for it. -/
  leads : Option String := none
  /-- The proofs that the model refines its specs, one for each refinement, with the suffix of
  its module's name: none for a model with one refinement. -/
  refs : List (String × String) := []

/-- A `leads_to` property with the one level of its ranking: name, predicates, rank, helper. -/
structure LeadD where
  name : String
  p : TExpr
  q : TExpr
  rank : RankD
  helper : Nat

/-- The model's first `leads_to` property that a ranking names, by the last part of the
ranking's target. A ranking of more than one case or level is not supported yet. -/
def leadOf (leads : List (String × TExpr × TExpr)) (rs : List RankingD) : Except String (Option LeadD) := do
  for (name, p, q) in leads do
    if let some r := rs.find? (·.target.endsWith ("::" ++ name)) then
      match r.cases with
      | [{ guard := none, levels := [{ rank, helper := some helper }] }] =>
        return some { name, p, q, rank, helper }
      | _ => throw s!"{name}: a ranking of more than one case or level, or without a helper"
  return none

/-- The evaluated parts of a leads-to: the predicates, the rank and the helper's successors. -/
structure LeadT where
  d : LeadD
  p : T
  q : T
  rank : T
  hsuccs : List (List T × SV)

/-- The evaluated parts of a refinement: the mapping, the spec's successors and those of its
fairness actions at the image, the ranking's rank and helper, and the successors of the model's
fairness actions. -/
structure RefT where
  mv : SV
  next : List (List T × SV)
  fair : List (List (List T × SV))
  /-- The ranking's rank, helper and the helper's successors; none for a spec without
  fairness. -/
  ranked : Option (T × Nat × List (List T × SV))
  mfair : List (List (List T × SV))

/-- What the writer of a ranked level needs of the model's proof. -/
structure W where
  pre : String
  /-- The predicates of `Safe.lean`, to unfold. -/
  unfoldAll : String
  fieldPat : String
  /-- The split on the fields that bound ranges. -/
  splitTac : String
  lay : Lay

def heavy : String := "set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\n"

/-- Opens the state for a condition that evaluates nothing: `Small` is dropped, the other
predicates and `more` unfolded, the fields named. -/
def W.openV (w : W) (more : String) : String :=
  s!"  obtain ⟨-, hI⟩ := hI\n  simp only [{w.unfoldAll.replace "Small, " ""}, {more}] at *\n" ++
    s!"  rcases x with {w.fieldPat}\n  simp only at *"

/-- A condition universal over the list `lst` of successors. -/
def W.listTac (w : W) (lst more : String) : String :=
  s!"  unfold {lst}\n  simp only [List.forall_mem_append, forall_mem_ite_nil, List.forall_mem_cons,\n" ++
    "    List.not_mem_nil, false_imp_iff, implies_true, and_true]\n" ++ w.openV more ++
    "\n  all_goals (repeat' first | refine ⟨?_, ?_⟩ | intro _)\n  all_goals grind\n\n"

/-- One ranked level on the states of `U` (`ShallowExit`), named by `sfx`: the rank, the
helper's successors and equation, the four conditions and the structure `exit{sfx}`. `u` is
`U x` as Lean source, `uDefs` what unfolds it. -/
def exitSrc (w : W) (M : Model) (sfx u uDefs : String) (rank : T) (helper : Nat)
    (hsuccs : List (List T × SV)) : Except String String := do
  let some f := M.fairness[helper]? | throw "the helper is not in the fairness"
  let x := "x"
  let items ← hsuccs.mapM fun (gs, v) => do return (gs, stLit (← w.lay.assign x v))
  let fairN := s!"{w.pre}Fair{helper}"
  let (rk, hs) := (s!"rank{sfx}", s!"hsuccs{sfx}")
  let more := s!"{uDefs}, {rk}"
  let hyps := s!"(x : St) (hC : C x) (hI : I x) (hu : {u})"
  return s!"/-- The ranking's rank. -/\ndef {rk} (x : St) : Int := {T.int x rank}\n\n" ++
    s!"/-- The successors by the helper, the fairness action `{fairN}`. -/\n" ++
    s!"def {hs} (x : St) : List St :=\n  {listSrc x items}\n\n" ++
    heavy ++ s!"theorem helper{sfx}_eq (x : St) (hC : C x) (hI : I x) :\n" ++
    s!"    {w.pre}.evA (Model.env (enc x)) {fairN} = (({hs} x).map enc, false) := by\n" ++
    s!"  simp only [{w.unfoldAll}] at hC hI\n  unfold {hs}\n  ev [{fairN}]\n\n" ++
    s!"theorem helper{sfx}_succs (x : St) (hC : C x) (hI : I x) :\n" ++
    s!"    ({w.pre}.evA (Model.env (enc x)) {fairN}).1 = ({hs} x).map enc := by\n" ++
    s!"  rw [helper{sfx}_eq x hC hI]\n\n" ++
    heavy ++ s!"/-- **No step raises the rank** where `U` holds. -/\n" ++
    s!"theorem edge_le{sfx} {hyps} :\n    ∀ y ∈ succs x, C y → {rk} y ≤ {rk} x := by\n" ++
    w.listTac "succs" more ++
    heavy ++ s!"/-- **A step of the helper lowers it.** -/\n" ++
    s!"theorem edge_lt{sfx} {hyps} :\n    ∀ y ∈ {hs} x, C y → {rk} y < {rk} x := by\n" ++
    w.listTac hs more ++
    heavy ++ s!"theorem rank_nn{sfx} {hyps} : 0 ≤ {rk} x := by\n" ++
    w.openV more ++ w.splitTac ++ "\n  all_goals grind\n\n" ++
    heavy ++ "/-- **The helper is enabled**, in the constrained system. -/\n" ++
    s!"theorem en{sfx} {hyps} :\n    ∃ y ∈ {hs} x, C y := by\n" ++
    s!"  unfold {hs}\n  simp only [exists_mem_append, exists_mem_ite_nil, exists_mem_cons, exists_mem_nil,\n" ++
    "    or_false]\n" ++
    -- the witness depends on the fields that bound ranges: split on them
    w.openV more ++ w.splitTac ++ "\n  all_goals grind\n\n" ++
    s!"/-- The ranked level. -/\ndef exit{sfx} : ShallowExit shallow fun x => {u} where\n" ++
    s!"  dec := dec\n  dec_enc := dec_enc\n  rank := {rk}\n" ++
    s!"  k := {helper}\n  a := \{ strong := {f.strong}, act := {fairN} }\n  ha := rfl\n" ++
    s!"  hsuccs := {hs}\n  helper_eq := helper{sfx}_succs\n" ++
    s!"  rank_nn := rank_nn{sfx}\n  en := en{sfx}\n  edge_le := edge_le{sfx}\n  edge_lt := edge_lt{sfx}\n\n"

/-- The layout of a model's states: that of its initial states, joined with that of the states a
short breadth-first exploration reaches, so that a constructor no initial state shows has its
payload laid out. Only the layout is read off these states, and it is not trusted: a wrong one
fails the generated proof, not its soundness. -/
def layOf (M : Model) (pre : String) (inits : List Val) (budget : Nat := 500) : Except String Lay := do
  let some (v0 :: vs) := some inits | throw "init gives no state"
  let mut l ← vs.foldlM (fun l v => do l.join (← Lay.ofVal pre v)) (← Lay.ofVal pre v0)
  let mut seen := inits
  let mut queue := inits
  let mut n := inits.length
  while n < budget do
    let s :: rest := queue | break
    queue := rest
    let (ss, err) := M.evA (Model.env s) M.next
    if err then continue
    for t in ss do
      unless seen.contains t do
        seen := t :: seen
        queue := queue ++ [t]
        n := n + 1
        l ← l.join (← Lay.ofVal pre t)
  return l

def moduleOf (file : File) (deps : List (String × String × String × File))
    (treeMod tree fileName model dir : String) (refIndices : List Nat) : Except String Gen3 := do
  let ns := "Pipeline.Proofs.Gen." ++ (dir.splitOn "/").getLast!
  let modBase := ".".intercalate (dir.splitOn "/")
  let depFiles := deps.map fun (n, _, _, f) => (n, f)
  -- a model whose state uses a type of another file elaborates only with that file
  let safeDeps := (elabModel file model).toOption.isNone
  let d ← elabFull file model (deps := if safeDeps then depFiles else [])
  let M := d.model
  let pre := "m"
  if M.deadlock && M.terminal.isSome then throw "a model that checks deadlock with a terminal predicate"
  let (initVals, initErr) := M.evA (fun _ => none) M.init
  if initErr then throw "init errs"
  let l ← layOf M "s" initVals
  let flds := l.fields
  let x := "x"
  let some ind := d.inductiveInv | throw "the inductive list does not elaborate"
  let tag {α} (what : String) (r : Except String α) : Except String α :=
    r.mapError (s!"{what}: " ++ ·)
  let c0 : Ctx := { bounds := [], env := [("self", l.sv)] }
  let tyB ← tag "the declared types" <| match ind.head? with
    | some ty => (do asBool (← ev c0 ty) : G T).run' {}
    | none => pure T.tt
  let c : Ctx := { c0 with bounds := boundsOf tyB }
  let rankDeps := if safeDeps then depFiles else []
  let lead ← tag "rankings" <| do leadOf d.leads (← elabRankings file model (deps := rankDeps))
  -- every refinement of the model, by index
  let refds := refIndices.filterMap fun k => ((elabRefine file depFiles model k).toOption).map (k, ·)
  -- the refinement's ranking: the one whose target is not a `leads_to` property
  let refRank ← tag "rankings" <| do
    let rs ← elabRankings file model (deps := rankDeps)
    match rs.find? fun r => !(d.leads.any fun (n, _, _) => r.target.endsWith ("::" ++ n)) with
    | some { cases := [{ guard := none, levels := [{ rank, helper := some k }] }], .. } =>
      pure (some (rank, k))
    | some _ => throw "a refinement ranking of more than one case or level, or without a helper"
    | none => pure none
  let refLs ← tag "the spec's layout" <| refds.mapM fun (_, r) => do
    let (avs, aerr) := r.spec.evA (fun _ => none) r.spec.init
    if aerr then throw "the spec's init errs"
    layOf r.spec "a" avs
  let ((cons, inds, invs, succs, leadT, refT), facts) ← tag "evaluation" <| (do
    let at_ {α} (what : String) (g : G α) : G α := fun st => (g st).mapError (s!"{what}: " ++ ·)
    let cons ← at_ "constraints" <| M.constraints.mapM fun e => do asBool (← ev c e)
    let inds ← at_ "inductive" <| ind.mapM fun e => do asBool (← ev c e)
    let invs ← at_ "invariants" <| M.invs.mapM fun e => do asBool (← ev c e)
    let succs ← at_ "next" <| evA c M.next
    let leadT ← lead.mapM fun d => do
      let some f := M.fairness[d.helper]? | throw "the helper is not in the fairness"
      return { d, p := ← asBool (← ev c d.p), q := ← asBool (← ev c d.q),
               rank := ← (match d.rank with
                 | .fn e => do asInt (← ev c e)
                 | .lit n => pure (T.lit n) : G T),
               hsuccs := ← evA c f.act : LeadT }
    let refT ← refds.mapM fun (k, r) => at_ s!"refinement {k}" do
      let mv ← at_ "mapping" <| ev c r.map
      let cA : Ctx := { c with env := [("self", mv)] }
      -- a spec without fairness needs no ranking
      let rk ← if r.spec.fairness.isEmpty then pure none else do
        let some rd := refRank | throw "a refinement without a ranking of one level"
        let some hf := M.fairness[rd.2]? | throw "the helper is not in the fairness"
        let rank ← (match rd.1 with
          | .fn e => do asInt (← ev c e)
          | .lit n => pure (T.lit n) : G T)
        pure (some (rank, rd.2, ← evA c hf.act))
      return ({ mv, next := ← evA cA r.spec.next,
                fair := ← r.spec.fairness.mapM fun f => evA cA f.act,
                ranked := rk, mfair := ← M.fairness.mapM fun f => evA c f.act } : RefT)
    return (cons, inds, invs, succs, leadT, refT) : G _).run {}
  let items ← succs.mapM fun (gs, v) => do return (gs, stLit (← l.assign x v))
  -- a sum whose payload has fields: `elab` reads it under a guard (`sym_eval_ctx`)
  let symEval := if l.hasPayload then "sym_eval_ctx" else "sym_eval"
  let intFlds := flds.filter (·.2) |>.map (·.1)
  let small := if intFlds.isEmpty then "True" else
    " ∧ ".intercalate (intFlds.map fun f => s!"-{smallBound} ≤ x.{f} ∧ x.{f} ≤ {smallBound}")
  -- the fields the bounds of a range mention: the proofs split on their values
  let splits := (facts.symRanges.flatMap fun (lo, hi) => lo.ifields ++ hi.ifields).eraseDups
  let splitSrc ← splits.mapM fun f => do
    let some (lo, hi) := c.bounds.lookup f | throw s!"no interval for {f}"
    return (f, ints lo hi)
  let lemmas := rangeLemmas (rangeFacts c.bounds facts) ++ updateLemmas (mapsOf l ++ refLs.flatMap mapsOf)
  let header (what : String) : String :=
    s!"/-! Generated by `scripts/proofcert_shallow.lean` from `elab`'s model `{model}` of\n" ++
    s!"`{fileName}`: {what}. Do not edit. -/\n\n"
  let modelSrc := "import Pipeline.Model\n\n" ++ header "the model" ++
    s!"namespace {ns}\n\nopen TypedTLA\n\n" ++
    (← modelDefs s!"The model `{model}`" pre M) ++ s!"end {ns}\n"
  let preds := ["C", "Small", "Ind", "I", "H", "Good"]
  let shallowSrc := "import Pipeline.Model\nimport Pipeline.Shallow.Init\n\n" ++ header "its shallow model" ++
    s!"namespace {ns}\n\nopen TypedTLA Pipeline.Shallow\n\n" ++
    "/-- A state, laid out as the initial states are. -/\nstructure St where\n" ++
    String.join (flds.map fun (n, isInt) => s!"  ({n} : {if isInt then "Int" else "Bool"})\n") ++
    "  deriving DecidableEq\n\n" ++
    s!"/-- The state as the value `elab` lays it out. -/\ndef enc (x : St) : Val :=\n  {l.enc x}\n\n" ++
    conjDefs "C" "The state constraints." cons ++
    s!"/-- Every integer field is within `±2^31`. -/\ndef Small (x : St) : Prop := {small}\n" ++ decInst "Small" ++ "\n" ++
    conjDefs "Ind" "The model's `inductive` list, the declared types first." inds ++
    "/-- The inductive invariant without the constraint. -/\n" ++
    "def I (x : St) : Prop := Small x ∧ Ind x\n" ++ decInst "I" ++ "\n" ++
    conjDefs "H" "The model's invariants, the declared types first." invs ++
    "/-- What every successor holds, also one the constraint excludes: the invariant, from which\n" ++
    "the invariants evaluate to `true`. -/\n" ++
    "@[irreducible] def Good (x : St) : Prop := I x\n" ++ decInst "Good" ++
    "\n/-- The successors, in `next`'s order. -/\ndef succs (x : St) : List St :=\n  " ++
    listSrc x items ++ "\n\n" ++
    -- a ranked level reads a state off its encoding (`ShallowExit.dec_enc`)
    (if leadT.isNone && refT.all (·.ranked.isNone) then "" else
    s!"/-- The state a value encodes. -/\ndef dec (v : Val) : St :=\n  {stLit (l.dec "some v")}\n\n" ++
    "theorem dec_enc (x : St) : dec (enc x) = x := by\n  cases x\n" ++
    "  simp only [dec, enc, Option.bind, Val.fst?, Val.snd?, Val.entry?, Val.left?, Val.right?,\n" ++
    "    Val.int?, Val.bool?, Val.tag?_ite, Option.getD, List.getElem?_cons_zero,\n" ++
    "    List.getElem?_cons_succ, Option.map]\n\n") ++
    "/-! The ranges and map updates evaluation meets. -/\n\n" ++
    String.join (lemmas.map (·.2)) ++ s!"\nend {ns}\n"
  let defs := preds ++ names "C" cons.length ++ names "Ind" inds.length ++ names "H" invs.length
  let unfoldAll := ", ".intercalate defs
  let (shapeDefs, initTacSrc) ← tag "init" <| initProof
    { cfg := M.cfg, lay := l, sym := { bounds := [] }, unfoldAll } M.init
  let splitTac := String.join (splitSrc.map fun (f, vs) =>
    let alts := " ∨ ".intercalate (vs.map fun v => s!"{f} = {T.intLit v}")
    let pats := " | ".intercalate (vs.map fun _ => "rfl")
    s!"\n  have hs_{f} : {alts} := by omega\n  rcases hs_{f} with {pats}")
  let fieldPat := "⟨" ++ ", ".intercalate (flds.map (·.1)) ++ "⟩"
  let openSt := s!"try simp only [{unfoldAll}] at *\n  rcases x with {fieldPat}\n  simp only at *{splitTac}"
  let conNames := names "con" cons.length |>.map (· ++ "_eq")
  let conEqs := String.join ((List.range cons.length).map fun i =>
    s!"theorem con{i}_eq (x : St) :\n    {pre}.ev (Model.env (enc x)) {pre}Con{i} = .ok (.bool (decide (C{i} x))) := by\n" ++
    s!"  ev [{pre}Con{i}, C{i}]\n\n")
  let invEqs := String.join ((List.range invs.length).map fun i =>
    s!"set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\ntheorem inv{i}_eq (x : St) (h : Good x) :\n" ++
    s!"    {pre}.ev (Model.env (enc x)) {pre}Inv{i} = .ok (.bool true) := by\n" ++
    s!"  {openSt}\n  all_goals (ev [{pre}Inv{i}]; try grind)\n\n")
  let consSplit := String.join ((List.range cons.length).map fun i =>
    s!"\n  by_cases h{i} : C{i} x <;> simp [h{i}]")
  let rfls (n : Nat) := " | ".intercalate ((List.range n).map fun _ => "rfl")
  let memList (p : String) (n : Nat) := "[" ++ ", ".intercalate (names s!"{pre}{p}" n) ++ "]"
  let assumes :=
    if M.assumes.isEmpty then "  assumes := fun _ h => absurd h List.not_mem_nil\n" else
      s!"  assumes := fun φ hφ => by\n    have hφ : φ ∈ {memList "Assume" M.assumes.length} := hφ\n" ++
      "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ\n" ++
      s!"    rcases hφ with {rfls M.assumes.length}" ++
      String.join ((List.range M.assumes.length).map fun i => s!"\n    · ev [{pre}Assume{i}]") ++ "\n"
  let safeSrc :=
    "import Pipeline.ShallowCert\nimport Pipeline.Shallow.Lemmas\nimport Pipeline.Shallow.Init\n" ++
    "import Pipeline.Surface.Verify\n" ++
    s!"import {treeMod}\n" ++
    (if safeDeps then String.join (deps.map fun (_, md, _, _) => s!"import {md}\n") else "") ++
    s!"import {modBase}.Model\nimport {modBase}.Shallow\n\n" ++
    header "the proof that it is safe under its constraint" ++
    s!"namespace {ns}\n\nopen TypedTLA Pipeline.SymEval Pipeline.Surface Pipeline.Shallow\n\n" ++
    "set_option linter.unusedSimpArgs false\n\n" ++
    "/-- `sym_eval` with the facts of this model. -/\n" ++
    "syntax \"ev\" \" [\" Lean.Parser.Tactic.simpLemma,* \"]\" : tactic\n\n" ++
    "macro_rules\n  | `(tactic| ev [$ls,*]) => `(tactic|\n" ++
    s!"      {symEval} [$ls,*, Model.ev, Model.evA, Model.env, {pre}, enc, map_ite_nil,{if l.hasPayload then " map_nil_ite, ite_eq_iff, Val.inl.injEq, Val.inr.injEq, reduceCtorEq," else ""}\n        " ++
    ", ".intercalate (lemmas.map (·.1)) ++
    ",\n        Bool.and_assoc, Bool.or_assoc, and_assoc, or_assoc, Pipeline.Shallow.tag_or,\n" ++
    "        Pipeline.Shallow.tag_andNot, Pipeline.Shallow.tag_orNot, Pipeline.Shallow.tag_and])\n\n" ++
    (if safeDeps then
      s!"/-- The files `{fileName}` uses, which its state's types are from. -/\n" ++
      "def deps : List (String × File) := [" ++
        ", ".intercalate (deps.map fun (n, _, t, _) => s!"(\"{n}\", {t})") ++ "]\n\n" ++
      "set_option maxRecDepth 100000 in\n" ++
      s!"theorem model_elab : (elabFull {tree} \"{model}\" (deps := deps)).map (·.model) = .ok {pre} := by\n  kernel_rfl\n\n"
    else "set_option maxRecDepth 100000 in\n" ++
      s!"theorem model_elab : elabModel {tree} \"{model}\" = .ok {pre} := by kernel_rfl\n\n") ++
    conEqs ++
    s!"theorem stateIn_eq (x : St) : {pre}.stateIn (enc x) = some (decide (C x)) := by\n" ++
    s!"  show Model.allOf {pre} (Model.env (enc x)) {memList "Con" cons.length} = _\n" ++
    s!"  simp only [{", ".intercalate ("Model.allOf" :: conNames ++ ["C"] ++ (if cons.isEmpty then ["decide_true"] else []))}]{consSplit}\n\n" ++
    "set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\n" ++
    "theorem next_eq (x : St) (hC : C x) (hI : I x) :\n" ++
    s!"    {pre}.evA (Model.env (enc x)) {pre}.next = ((succs x).map enc, false) := by\n" ++
    s!"  simp only [{unfoldAll}] at hC hI\n  unfold succs\n  ev [{pre}Next]\n\n" ++
    invEqs ++
    s!"theorem holds (x : St) (h : Good x) : {pre}.Holds (enc x) := by\n  intro φ hφ\n" ++
    s!"  have hφ : φ ∈ {memList "Inv" invs.length} := hφ\n" ++
    "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ\n" ++
    s!"  rcases hφ with {rfls invs.length}\n" ++
    String.join ((List.range invs.length).map fun i => s!"  · exact inv{i}_eq x h\n") ++ "\n" ++
    "set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\n" ++
    "/-- **Consecution**, also for the successors the constraint excludes. One goal for each\n" ++
    "successor and each value of the fields that bound ranges. -/\n" ++
    "theorem step_good (x : St) (hC : C x) (hI : I x) : ∀ y ∈ succs x, Good y := by\n" ++
    "  unfold succs\n  simp only [List.forall_mem_append, forall_mem_ite_nil, List.forall_mem_cons,\n" ++
    "    List.not_mem_nil, false_imp_iff, implies_true, and_true]\n" ++
    s!"  simp only [{unfoldAll}] at hC hI\n  rcases x with {fieldPat}\n  simp only at *{splitTac}\n" ++
    "  all_goals (repeat' first | refine ⟨?_, ?_⟩ | intro _)\n" ++
    "  all_goals (unfold Good I; refine ⟨?small, ?ind⟩\n" ++
    "             case small => simp only [Small]; first | omega | grind\n" ++
    s!"             case ind => simp only [{unfoldAll}]; grind)\n\n" ++
    "theorem step_inv (x : St) (hC : C x) (hI : I x) : ∀ y ∈ succs x, I y ∧ Good y :=\n" ++
    "  fun y hy => ⟨by have h := step_good x hC hI y hy; unfold Good at h; exact h,\n" ++
    "    step_good x hC hI y hy⟩\n\n" ++
    (if !M.deadlock then "" else
      heavy ++ "/-- **No deadlock**: every state of the constraint and the invariant has a successor.\n" ++
      "(`y = y` keeps the list's structure through `simp`, which would drop `True`.) -/\n" ++
      "theorem succs_ne (x : St) (hC : C x) (hI : I x) : ∃ y ∈ succs x, y = y := by\n" ++
      "  unfold succs\n  simp only [exists_mem_append, exists_mem_ite_nil, exists_mem_cons, exists_mem_nil,\n" ++
      "    or_false]\n" ++
      s!"  simp only [{unfoldAll}] at hC hI\n  rcases x with {fieldPat}\n  simp only at *{splitTac}\n  all_goals grind\n\n" ++
      s!"theorem quiet (x : St) (hC : C x) (hI : I x) : {pre}.Quiet (enc x) := fun _ h => by\n" ++
      "  rw [next_eq x hC hI] at h\n  obtain ⟨y, hy, -⟩ := succs_ne x hC hI\n" ++
      "  rw [List.map_eq_nil_iff] at h\n  simp [h] at hy\n\n") ++
    "theorem good_of (x : St) (_hC : C x) (hI : I x) : Good x := by\n  unfold Good\n  exact hI\n\n" ++
    shapeDefs ++
    "set_option maxRecDepth 100000 in\n" ++
    "/-- **The initial states**, by `init`'s choices: none errs, each is a state of `C` and `I`. -/\n" ++
    s!"theorem initOk : AllOk (fun s => ∃ x, s = enc x ∧ C x ∧ I x) ({pre}.evA (fun _ => none) {pre}.init) := by\n" ++
    s!"  show AllOk _ (evalActionM {pre}.cfg _ {pre}Init)\n  unfold {pre}Init\n" ++ initTacSrc ++ "\n" ++
    "set_option maxRecDepth 100000 in\n" ++
    s!"theorem init_ne : ({pre}.evA (fun _ => none) {pre}.init).1 ≠ [] := by decide +kernel\n\n" ++
    s!"/-- **The shallow model** with its equations and verification conditions. -/\n" ++
    s!"def shallow : ShallowCert {pre} where\n" ++
    "  St := St\n  enc := enc\n  C := C\n  decC := inferInstance\n  I := I\n  Good := Good\n" ++
    "  succs := succs\n  noStepCons := rfl\n  noStepProps := rfl\n" ++ assumes ++
    "  init_err := initOk.1\n  init_ne := init_ne\n  stateIn_eq := stateIn_eq\n  next_eq := next_eq\n" ++
    "  holds := holds\n" ++
    (if M.deadlock then "  quiet := quiet\n" else "  quiet := fun _ _ _ => ShallowCert.quiet_of_deadlock rfl _\n") ++
    "  init_inv := initOk.2\n  good_of := good_of\n  step_inv := step_inv\n\n" ++
    s!"/-- **`{model}` of `{fileName}` is safe under its constraint**, by its `inductive` invariant. -/\n" ++
    (if safeDeps then
      s!"theorem safe : ∃ M, (elabFull {tree} \"{model}\" (deps := deps)).map (·.model) = .ok M ∧ SafeC M :=\n" ++
      s!"  ⟨{pre}, model_elab, shallow.safeC⟩\n\n"
    else s!"theorem safe : ElabSafeC (.elab {tree} []) \"{model}\" := ofElab_elab model_elab shallow.safeC\n\n") ++
    s!"end {ns}\n\n#print axioms {ns}.safe\n"
  let w : W := { pre, unfoldAll, fieldPat, splitTac, lay := l }
  let leadsSrc ← leadT.mapM fun lt => do
    let evEq (n e d : String) :=
      heavy ++ s!"theorem {n}_eq (x : St) (hC : C x) (hI : I x) :\n" ++
      s!"    {pre}.ev (Model.env (enc x)) {e} = .ok (.bool (decide ({d} x))) := by\n" ++
      s!"  simp only [{unfoldAll}] at hC hI\n  {openSt}\n  all_goals (ev [{e}, {d}]; try grind)\n\n"
    let exitS ← exitSrc w M "" "LP x ∧ ¬ LQ x" "LP, LQ" lt.rank lt.d.helper lt.hsuccs
    return "import Pipeline.ShallowLeads\n" ++
      s!"import {modBase}.Safe\n\n" ++
      header s!"the proof of its property `{lt.d.name}`" ++
      s!"namespace {ns}\n\nopen TypedTLA Pipeline.SymEval Pipeline.Surface Pipeline.Shallow\n\n" ++
      "set_option linter.unusedSimpArgs false\n\n" ++
      defsOf "TypedTLA.Expr" [s!"{pre}LeadP", s!"{pre}LeadQ"] [lt.d.p, lt.d.q] ++
      "set_option maxRecDepth 100000 in\n" ++
      s!"/-- **The predicates of the leads-to are the ones `elabFull` gives** for `{lt.d.name}`. -/\n" ++
      s!"theorem leads_elab :\n    Except.map (fun r : Meaning => (r.model, r.leads.lookup \"{lt.d.name}\"))\n" ++
      s!"      ((Frontend.elab {tree} []).meaning \"{model}\") = .ok ({pre}, some ({pre}LeadP, {pre}LeadQ)) := by\n  kernel_rfl\n\n" ++
      s!"/-- The leads-to's premise. -/\ndef LP (x : St) : Prop := {T.prop x lt.p}\n" ++ decInst "LP" ++
      s!"\n/-- The leads-to's conclusion. -/\ndef LQ (x : St) : Prop := {T.prop x lt.q}\n" ++ decInst "LQ" ++ "\n" ++
      evEq "lp" s!"{pre}LeadP" "LP" ++ evEq "lq" s!"{pre}LeadQ" "LQ" ++
      String.join (["p", "q"].map fun w =>
        s!"theorem {w}_eq (x : St) (hC : C x) (hI : I x) :\n" ++
        s!"    {pre}.ev (Model.env (enc x)) {pre}Lead{w.toUpper} = .ok (.bool true) ↔ L{w.toUpper} x := by\n" ++
        s!"  rw [l{w}_eq x hC hI]; simp\n\n") ++
      heavy ++ s!"/-- **The region is closed**: a step from `p ∧ ¬q` stays in `p`. -/\n" ++
      "theorem stay (x : St) (hC : C x) (hI : I x) (hp : LP x) (hq : ¬ LQ x) :\n" ++
      "    ∀ y ∈ succs x, C y → LP y := by\n" ++ w.listTac "succs" "LP, LQ" ++
      exitS ++
      s!"/-- The leads-to's certificate: the shallow model, the rank and the helper. -/\n" ++
      s!"def leads : ShallowLeads shallow {pre}LeadP {pre}LeadQ where\n" ++
      "  Pp := LP\n  Qp := LQ\n  p_eq := p_eq\n  q_eq := q_eq\n  stay := stay\n  exit := exit\n\n" ++
      s!"/-- **`{model}` of `{fileName}` has its property `{lt.d.name}`** under its constraint and its\n" ++
      "fairness, by its `inductive` invariant and the ranking it names. -/\n" ++
      s!"theorem leadsTo : ElabLeadsToFC (.elab {tree} []) \"{model}\" \"{lt.d.name}\" :=\n" ++
      "  OfElabLeads.of_parts leads_elab leads.leadsToFC\n\n" ++
      s!"end {ns}\n\n#print axioms {ns}.leadsTo\n"
  let multi := refIndices.length > 1
  let refSrcs ← ((refds.zip refLs).zip refT).mapM fun (((k, r), lA), rt) => tag s!"refinement {k}" do
      let nsR := if multi then s!"{ns}.Ref{k}" else ns
      let kArg := if k == 0 then "" else s!" {k}"
      let aflds := lA.fields
      let lit (v : SV) : Except String String := do return stLit (← lA.assign x v)
      let aitems ← rt.next.mapM fun (gs, v) => do return (gs, ← lit v)
      let fSrc ← lit rt.mv
      let copied := (← lA.assign x rt.mv).filterMap fun (_, src) =>
        if src.startsWith "x." && (src.drop 2).all (fun ch => ch.isAlphanum || ch == '_')
        then some (src.drop 2).toString else none
      let (avs, _) := r.spec.evA (fun _ => none) r.spec.init
      let initsA ← avs.mapM fun v => lit (SV.ofVal v)
      let nA := r.spec.fairness.length
      -- with variants, the guards meet negated conjunctions from both sides: one normal form
      let normA := if l.hasPayload || lA.hasPayload then ", Decidable.imp_iff_not_or, Bool.not_eq_true" else ""
      unless r.spec.fairness.all (!·.strong) do throw "a spec with strong fairness"
      let depsSrc := "[" ++ ", ".intercalate (deps.map fun (n, _, t, _) => s!"(\"{n}\", Surface.{t})") ++ "]"
      let memSimp := "List.mem_append, mem_ite_nil, List.mem_cons, List.not_mem_nil, or_false"
      -- the spec's fairness actions at the image, and a ranked level where each is enabled
      let afairs ← (List.range nA).mapM fun i => do
        let items ← (rt.fair[i]?.getD []).mapM fun (gs, v) => do return (gs, ← lit v)
        let exitS ← exitSrc w M s!"A{i}" s!"∃ a ∈ afair{i} x, a ≠ F x"
          s!"afair{i}, F, exists_mem_append, exists_mem_ite_nil, exists_mem_cons, exists_mem_nil, or_false, ne_eq, StA.mk.injEq"
          (rt.ranked.map (·.1) |>.getD T.tt) (rt.ranked.map (·.2.1) |>.getD 0) (rt.ranked.map (·.2.2) |>.getD [])
        return s!"/-- The successors of the spec's fairness action `specFair{i}` at the image. -/\n" ++
          s!"def afair{i} (x : St) : List StA :=\n  {listSrc x items}\n\n" ++
          heavy ++ s!"theorem afair{i}_eq (x : St) (hC : C x) (hI : I x) :\n" ++
          s!"    (spec.evA (Model.env (encA (F x))) specFair{i}).1 = (afair{i} x).map encA := by\n" ++
          s!"  simp only [{unfoldAll}] at hC hI\n  unfold afair{i}\n" ++
          -- `dsimp` unfolds the image everywhere, also in the decidability instances of its `if`s
          "  dsimp only [F, encA]\n" ++
          s!"  ev [specFair{i}, encA, F, spec, evalOneOfList_bool2, ite_nil_append_not,\n" ++
          "    ite_nil_append_not_assoc, map_nil_ite, map_ite, ite_nil_append_same,\n" ++
          s!"    ite_nil_append_same_assoc, List.cons_append, List.nil_append{normA}]\n\n" ++ exitS
      -- the model's fairness actions step as `next` does
      let msubs ← (List.range M.fairness.length).mapM fun j => do
        let items ← (rt.mfair[j]?.getD []).mapM fun (gs, v) => do return (gs, stLit (← l.assign x v))
        return s!"/-- The successors of the model's fairness action `{pre}Fair{j}`. -/\n" ++
          s!"def fsuccs{j} (x : St) : List St :=\n  {listSrc x items}\n\n" ++
          heavy ++ s!"theorem mfair{j}_eq (x : St) (hC : C x) (hI : I x) :\n" ++
          s!"    ({pre}.evA (Model.env (enc x)) {pre}Fair{j}).1 = (fsuccs{j} x).map enc := by\n" ++
          s!"  simp only [{unfoldAll}] at hC hI\n  unfold fsuccs{j}\n  ev [{pre}Fair{j}]\n\n" ++
          heavy ++ s!"/-- **The sub-action condition** of `{pre}Fair{j}`. -/\n" ++
          s!"theorem msub{j} (x : St) : ∀ y ∈ fsuccs{j} x, y ∈ succs x := by\n" ++
          s!"  unfold fsuccs{j} succs\n  simp only [List.forall_mem_append, forall_mem_ite_nil, List.forall_mem_cons,\n" ++
          "    List.not_mem_nil, false_imp_iff, implies_true, and_true]\n" ++
          "  all_goals (repeat' first | refine ⟨?_, ?_⟩ | intro _)\n" ++
          s!"  all_goals (simp only [{memSimp}]; grind)\n\n"
      let mfairLit := "[" ++ ", ".intercalate ((List.range M.fairness.length).zip M.fairness |>.map
        fun (j, f) => s!"(\{ strong := {f.strong}, act := {pre}Fair{j} } : Fair)") ++ "]"
      let afairLit := "[" ++ ", ".intercalate ((List.range nA).map
        fun i => s!"(\{ strong := false, act := specFair{i} } : Fair)") ++ "]"
      let rflsN (n : Nat) := " | ".intercalate ((List.range n).map fun _ => "rfl")
      let (shapeDefs, initTacSrc) ← initProof
        { cfg := M.cfg, lay := l, sym := { bounds := [] }, unfoldAll, pre := "r",
          leaf := some fun as =>
            -- split on the choices the mapping copies: then the spec's initial states that can
            -- match are a few, and `simp` drops the others
            let vs := as.filterMap fun (n, src) =>
              if copied.contains n && src.all (fun ch => ch.isAlphanum || ch == '_') && !(src.all Char.isDigit)
                && src != "true" && src != "false" then some src else none
            let cases := String.join (vs.eraseDups.map fun v => s!"cases {v} <;> ")
            s!"(by\n        refine (fun h => ⟨h, ?_⟩) (by simp only [{unfoldAll}]; grind)\n" ++
            s!"        simp only [{unfoldAll}] at h\n" ++
            s!"        {cases}(simp only [F, initsA, List.mem_cons, List.not_mem_nil, or_false, StA.mk.injEq,\n" ++
            "          Bool.not_true, Bool.not_false, Bool.false_eq_true, false_and, and_false, false_or,\n" ++
            "          or_false, true_and, and_true] at h ⊢ <;> grind))" } M.init
      let sfx := if multi then toString k else ""
      pure <| (sfx, ·) <|
        "import Pipeline.ShallowRef\n" ++
        String.join (deps.map fun (_, md, _, _) => s!"import {md}\n") ++
        s!"import {modBase}.Safe\n\n" ++
        header s!"the proof that it refines its spec{if multi then s!" of refinement {k}" else ""}" ++
        s!"namespace {nsR}\n\nopen TypedTLA Pipeline.SymEval Pipeline.Shallow\n\n" ++
        "set_option linter.unusedSimpArgs false\n\n" ++
        (← modelDefs "The spec" "spec" r.spec) ++
        defsOf "TypedTLA.Expr" [s!"{pre}Map"] [r.map] ++
        (if safeDeps then "" else
          s!"/-- The files `{fileName}` uses. -/\ndef deps : List (String × Surface.File) := {depsSrc}\n\n") ++
        "set_option maxRecDepth 100000 in\n" ++
        "/-- **The spec and the mapping are the ones `elabRefine` gives.** -/\n" ++
        s!"theorem refine_elab :\n    Surface.elabRefine Surface.{tree} deps \"{model}\"{kArg} = .ok \{ model := {pre}, spec := spec, map := {pre}Map } := by\n  kernel_rfl\n\n" ++
        "/-- A state of the spec, laid out as its initial states are. -/\nstructure StA where\n" ++
        String.join (aflds.map fun (n, isInt) => s!"  ({n} : {if isInt then "Int" else "Bool"})\n") ++
        "  deriving DecidableEq\n\n" ++
        s!"def encA (a : StA) : Val :=\n  {lA.enc "a"}\n\n" ++
        s!"/-- The mapping. -/\ndef F (x : St) : StA :=\n  {fSrc}\n\n" ++
        s!"/-- The spec's successors of the image, in its `next`'s order. -/\n" ++
        s!"def asuccs (x : St) : List StA :=\n  {listSrc x aitems}\n\n" ++
        "/-- The spec's initial states. -/\ndef initsA : List StA :=\n  [" ++ ",\n   ".intercalate initsA ++ "]\n\n" ++
        heavy ++ "theorem map_eq (x : St) (h : Good x) :\n" ++
        s!"    {pre}.ev (Model.env (enc x)) {pre}Map = .ok (encA (F x)) := by\n" ++
        s!"  {openSt}\n  all_goals (ev [{pre}Map, encA, F]; try grind)\n\n" ++
        heavy ++ "theorem next_eqA (x : St) (hC : C x) (hI : I x) :\n" ++
        "    (spec.evA (Model.env (encA (F x))) spec.next).1 = (asuccs x).map encA := by\n" ++
        s!"  simp only [{unfoldAll}] at hC hI\n  unfold asuccs\n" ++
        "  dsimp only [F, encA]\n" ++
        "  ev [specNext, encA, F, spec, evalOneOfList_bool2, ite_nil_append_not,\n" ++
        "    ite_nil_append_not_assoc, map_nil_ite, map_ite, ite_nil_append_same,\n" ++
        s!"    ite_nil_append_same_assoc, List.cons_append, List.nil_append{normA}]\n\n" ++
        heavy ++ "/-- **The step simulation**, also into the states the constraint excludes. -/\n" ++
        "theorem sim (x : St) (hC : C x) (hI : I x) :\n    ∀ y ∈ succs x, I y → F y ∈ asuccs x ∨ F y = F x := by\n" ++
        "  unfold succs F asuccs\n  simp only [List.forall_mem_append, forall_mem_ite_nil, List.forall_mem_cons,\n" ++
        "    List.not_mem_nil, false_imp_iff, implies_true, and_true]\n" ++ w.openV "Small" ++ splitTac ++ "\n" ++
        "  all_goals (repeat' first | refine ⟨?_, ?_⟩ | intro _)\n" ++
        s!"  all_goals (simp only [{unfoldAll.replace "Small, " ""}, {memSimp}, StA.mk.injEq] at *; grind (splits := 100))\n\n" ++
        "set_option maxRecDepth 100000 in\n" ++
        "theorem specInit_eq : spec.evA (fun _ => none) spec.init = (initsA.map encA, false) := by\n  kernel_rfl\n\n" ++
        shapeDefs ++ heavy ++
        "/-- **The initial states map to the spec's**, by `init`'s choices. -/\n" ++
        s!"theorem initA : AllOk (fun s => ∃ x, s = enc x ∧ (C x ∧ I x) ∧ F x ∈ initsA)\n" ++
        s!"    ({pre}.evA (fun _ => none) {pre}.init) := by\n" ++
        s!"  show AllOk _ (evalActionM {pre}.cfg _ {pre}Init)\n  unfold {pre}Init\n" ++ initTacSrc ++ "\n" ++
        s!"theorem init_sim : ∀ s ∈ ({pre}.evA (fun _ => none) {pre}.init).1,\n" ++
        "    ∃ x, s = enc x ∧ C x ∧ I x ∧ spec.Init (encA (F x)) := by\n" ++
        "  intro s hs\n  obtain ⟨x, rfl, ⟨hC, hI⟩, hA⟩ := initA.2 s hs\n" ++
        "  refine ⟨x, rfl, hC, hI, ?_⟩\n" ++
        "  show encA (F x) ∈ (spec.evA (fun _ => none) spec.init).1\n" ++
        "  rw [specInit_eq]\n  exact List.mem_map_of_mem hA\n\n" ++
        String.join afairs ++ String.join msubs ++
        "/-- The successors of the spec's fairness actions, by index. -/\n" ++
        "def afair (i : Nat) (x : St) : List StA :=\n  match i with\n" ++
        String.join ((List.range nA).map fun i => s!"  | {i} => afair{i} x\n") ++ "  | _ => []\n\n" ++
        s!"/-- **`{model}` refines its spec**, over the shallow model. -/\n" ++
        s!"def ref : ShallowRef shallow spec {pre}Map where\n" ++
        "  StA := StA\n  encA := encA\n  F := F\n  map_eq := map_eq\n  asuccs := asuccs\n" ++
        "  next_eqA := next_eqA\n  init_sim := init_sim\n  sim := sim\n" ++
        (if nA == 0 then
          "  weak := fun b hb => absurd hb (by simp [spec])\n  afair := afair\n" ++
          "  fair_eq := fun i b hb => absurd hb (by simp [spec])\n" ++
          "  exit := fun i b hb => absurd hb (by simp [spec])\n"
        else
        s!"  weak := fun b hb => by\n    have hb : b ∈ {afairLit} := hb\n" ++
        s!"    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb\n    rcases hb with {rflsN nA} <;> rfl\n" ++
        "  afair := afair\n" ++
        "  fair_eq := fun i b hb x hC hI => by\n    match i with\n" ++
        String.join ((List.range nA).map fun i =>
          s!"    | {i} =>\n      have hb : (some (\{ strong := false, act := specFair{i} } : Fair)) = some b := hb\n" ++
          s!"      cases hb\n      exact afair{i}_eq x hC hI\n") ++
        s!"    | _ + {nA} => exact absurd hb (by simp [spec])\n" ++
        "  exit := fun i b hb => match i with\n" ++
        String.join ((List.range nA).map fun i => s!"    | {i} => exitA{i}\n") ++
        s!"    | _ + {nA} => absurd hb (by simp [spec])\n") ++
        (if M.fairness.isEmpty then s!"  sub := fun a ha => absurd ha (by simp [{pre}])\n" else
        s!"  sub := fun a ha x hC hI s hs => by\n    have ha : a ∈ {mfairLit} := ha\n" ++
        s!"    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha\n    rcases ha with {rflsN M.fairness.length}\n" ++
        String.join ((List.range M.fairness.length).map fun j =>
          s!"    · have hs : s ∈ ({pre}.evA (Model.env (enc x)) {pre}Fair{j}).1 := hs\n" ++
          s!"      rw [mfair{j}_eq x hC hI] at hs\n      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs\n" ++
          s!"      exact List.mem_map_of_mem (msub{j} x y hy)\n")) ++ "\n" ++
        s!"/-- **`{model}` of `{fileName}` refines its spec** under its constraint, its fairness and the\n" ++
        "spec's, by its `inductive` invariant, the mapping and the ranking it names; the steps into the\n" ++
        "states the constraint excludes simulate too. -/\n" ++
        s!"theorem refines : Surface.ElabRefinesC (.elab Surface.{tree} deps) \"{model}\"{kArg} :=\n" ++
        "  ⟨_, refine_elab, rfl, ref.constrainedRefines, ref.simOut⟩\n\n" ++
        s!"end {nsR}\n\n#print axioms {nsR}.refines\n"
  return { model := modelSrc, shallow := shallowSrc, safe := safeSrc, leads := leadsSrc, refs := refSrcs }

def main (args : List String) : IO UInt32 := do
  let [fileName, model, dir] := args
    | IO.eprintln "usage: proofcert_shallow FILE MODEL DIR"; return 2
  let some (treeMod, tree, file) := files.lookup fileName
    | IO.eprintln s!"no tree for {fileName}"; return 2
  let deps := (depsOf fileName).filterMap fun n => (files.lookup n).map fun (md, t, f) => (n, md, t, f)
  -- the model's refinements: as many indices as `elabRefine` accepts
  let ks := (List.range 8).takeWhile fun k =>
    ((elabRefine file (deps.map fun (n, _, _, f) => (n, f)) model k).toOption).isSome
  match moduleOf file deps treeMod tree s!"specs/{fileName}.spock" model dir ks with
  | .error e => IO.eprintln e; return 1
  | .ok o =>
    IO.FS.createDirAll dir
    IO.FS.writeFile s!"{dir}/Model.lean" o.model
    IO.FS.writeFile s!"{dir}/Shallow.lean" o.shallow
    IO.FS.writeFile s!"{dir}/Safe.lean" o.safe
    if let some src := o.leads then IO.FS.writeFile s!"{dir}/Leads.lean" src
    for (sfx, src) in o.refs do IO.FS.writeFile s!"{dir}/Ref{sfx}.lean" src
    return 0
