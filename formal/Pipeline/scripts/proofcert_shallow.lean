import Pipeline.Surface.Elab
import Pipeline.Shallow.Gen
import Pipeline.Shallow.Write
import Pipeline.Surface.Gen.Ewd998
open Pipeline Pipeline.Surface Pipeline.Shallow TypedTLA

/-! Writes the proof that a model is safe under its constraint, by its `inductive` invariant
(F0017 M2b), as three Lean modules in a directory:

* `Model.lean`: the model `elab` makes, one definition for each part (`Pipeline/Shallow/Write`).
* `Shallow.lean`: its shallow model (`Pipeline/Shallow/Gen`): `St`, `enc`, `inits`, the
  constraint `C` (conjuncts `C0`, …), `Small`, the `inductive` list `Ind` (`Ind0`, …),
  `I := Small ∧ Ind`, the invariants `H` (`H0`, …), `succs`, and the facts about the ranges and
  map updates that evaluation meets.
* `Safe.lean`: the equations, the verification conditions, the `ShallowCert` and the theorem
  `ElabSafeC`. Every proof is one of a few tactics; nothing in it is specific to the model.

None of it is trusted: the kernel checks that `Model.lean` is what `elab` gives and that the
model evaluates to `Shallow.lean`'s terms.

    lake env lean --run scripts/proofcert_shallow.lean ewd998 four Pipeline/Proofs/Gen/Ewd998Four
-/

/-- The bound `Small` puts on every integer field: a product of two such fields, and a sum of
a few, stays within 64 bits. -/
def smallBound : Int := 2 ^ 31

/-- Initial states for each definition `initsK` and its `init_invK`. -/
def initChunk : Nat := 256

/-- The proofs `ps` of `p₀ ∧ (p₁ ∧ …)`. -/
def andTree (ps : List String) : String :=
  if ps.length == 1 then ps.headD "" else "⟨" ++ ", ".intercalate ps ++ "⟩"

/-- The syntax trees the generator knows: the file's name, the tree's module and definition. -/
def files : List (String × String × String × File) :=
  [("ewd998", "Pipeline.Surface.Gen.Ewd998", "Gen.ewd998", Gen.ewd998)]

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

/-- An update of a map with these keys, at each key. -/
def updateLemmas (keyss : List (List Val)) : List (String × String) :=
  let keyss := keyss.foldl (fun acc ks =>
    if acc.any fun ks' => ks'.length == ks.length && (ks'.zip ks).all fun (a, b) => decide (a = b)
    then acc else acc ++ [ks]) []
  (keyss.zip (List.range keyss.length)).flatMap fun (keys, m) =>
    let n := keys.length
    let ix := List.range n
    let es (w : Nat → String) : String :=
      "[" ++ ", ".intercalate ((keys.zip ix).map fun (k, i) => s!"({reprStr k}, {w i})") ++ "]"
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

def moduleOf (file : File) (treeMod tree fileName model dir : String) : Except String Gen3 := do
  let ns := "Pipeline.Proofs.Gen." ++ (dir.splitOn "/").getLast!
  let modBase := ".".intercalate (dir.splitOn "/")
  let M ← elabModel file model
  let d ← elabFull file model
  let pre := "m"
  unless M.deadlock == false do throw "a model that checks deadlock"
  let (initVals, initErr) := M.evA (fun _ => none) M.init
  if initErr then throw "init errs"
  let some (v0 :: vs) := some initVals | throw "init gives no state"
  let l ← vs.foldlM (fun l v => do l.join (← Lay.ofVal "s" v)) (← Lay.ofVal "s" v0)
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
  let ((cons, inds, invs, succs), facts) ← tag "evaluation" <| (do
    let cons ← M.constraints.mapM fun e => do asBool (← ev c e)
    let inds ← ind.mapM fun e => do asBool (← ev c e)
    let invs ← M.invs.mapM fun e => do asBool (← ev c e)
    let succs ← evA c M.next
    return (cons, inds, invs, succs) : G _).run {}
  let items ← succs.mapM fun (gs, v) => do return (gs, stLit (← l.assign x v))
  let initSrc ← initVals.mapM fun v => do return stLit (← l.assign x (SV.ofVal v))
  -- Chunks of `initChunk` states: the kernel decides each chunk's `init_inv` in time
  -- linear in its length, and one long literal it does not.
  let chunks := (List.range ((initSrc.length + initChunk - 1) / initChunk)).map fun k =>
    (initSrc.drop (k * initChunk)).take initChunk
  let chunkIdx := List.range chunks.length
  let intFlds := flds.filter (·.2) |>.map (·.1)
  let small := if intFlds.isEmpty then "True" else
    " ∧ ".intercalate (intFlds.map fun f => s!"-{smallBound} ≤ x.{f} ∧ x.{f} ≤ {smallBound}")
  -- the fields the bounds of a range mention: the proofs split on their values
  let splits := (facts.symRanges.flatMap fun (lo, hi) => lo.ifields ++ hi.ifields).eraseDups
  let splitSrc ← splits.mapM fun f => do
    let some (lo, hi) := c.bounds.lookup f | throw s!"no interval for {f}"
    return (f, ints lo hi)
  let lemmas := rangeLemmas (rangeFacts c.bounds facts) ++ updateLemmas (mapsOf l)
  let header (what : String) : String :=
    s!"/-! Generated by `scripts/proofcert_shallow.lean` from `elab`'s model `{model}` of\n" ++
    s!"`{fileName}`: {what}. Do not edit. -/\n\n"
  let modelSrc := "import Pipeline.Model\n\n" ++ header "the model" ++
    s!"namespace {ns}\n\nopen TypedTLA\n\n" ++
    (← modelDefs s!"The model `{model}`" pre M) ++ s!"end {ns}\n"
  let preds := ["C", "Small", "Ind", "I", "H", "Good"]
  let shallowSrc := "import Pipeline.Model\n\n" ++ header "its shallow model" ++
    s!"namespace {ns}\n\nopen TypedTLA\n\n" ++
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
    String.join ((chunks.zip chunkIdx).map fun (ch, k) =>
      s!"\nset_option maxRecDepth 100000 in\n/-- Initial states {k * initChunk} to " ++
      s!"{k * initChunk + ch.length - 1}. -/\ndef inits{k} : List St := [\n  " ++
      ",\n  ".intercalate ch ++ "]\n") ++
    "\n/-- The initial states, in `init`'s order. -/\n" ++
    s!"def inits : List St := {" ++ ".intercalate (chunkIdx.map (s!"inits{·}"))}\n\n" ++
    "/-- The successors, in `next`'s order. -/\ndef succs (x : St) : List St :=\n  " ++
    listSrc x items ++ "\n\n" ++
    "/-! The ranges and map updates evaluation meets. -/\n\n" ++
    String.join (lemmas.map (·.2)) ++ s!"\nend {ns}\n"
  let defs := preds ++ names "C" cons.length ++ names "Ind" inds.length ++ names "H" invs.length
  let unfoldAll := ", ".intercalate defs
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
    s!"set_option maxRecDepth 100000 in\ntheorem inv{i}_eq (x : St) (h : Good x) :\n" ++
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
    "import Pipeline.ShallowCert\nimport Pipeline.Shallow.Lemmas\nimport Pipeline.Surface.Verify\n" ++
    s!"import {treeMod}\nimport {modBase}.Model\nimport {modBase}.Shallow\n\n" ++
    header "the proof that it is safe under its constraint" ++
    s!"namespace {ns}\n\nopen TypedTLA Pipeline.SymEval Pipeline.Surface\n\n" ++
    "set_option linter.unusedSimpArgs false\n\n" ++
    "/-- `sym_eval` with the facts of this model. -/\n" ++
    "syntax \"ev\" \" [\" Lean.Parser.Tactic.simpLemma,* \"]\" : tactic\n\n" ++
    "macro_rules\n  | `(tactic| ev [$ls,*]) => `(tactic|\n" ++
    s!"      sym_eval [$ls,*, Model.ev, Model.evA, Model.env, {pre}, enc, map_ite_nil,\n        " ++
    ", ".intercalate (lemmas.map (·.1)) ++
    ",\n        Bool.and_assoc, Bool.or_assoc, and_assoc, or_assoc, Pipeline.Shallow.tag_or,\n" ++
    "        Pipeline.Shallow.tag_andNot, Pipeline.Shallow.tag_orNot, Pipeline.Shallow.tag_and])\n\n" ++
    "set_option maxRecDepth 100000 in\n" ++
    s!"theorem model_elab : elabModel {tree} \"{model}\" = .ok {pre} := by kernel_rfl\n\n" ++
    conEqs ++
    s!"theorem stateIn_eq (x : St) : {pre}.stateIn (enc x) = some (decide (C x)) := by\n" ++
    s!"  show Model.allOf {pre} (Model.env (enc x)) {memList "Con" cons.length} = _\n" ++
    s!"  simp only [Model.allOf, {", ".intercalate conNames}, C]{consSplit}\n\n" ++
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
    "             case small => simp only [Small]; omega\n" ++
    s!"             case ind => simp only [{unfoldAll}]; grind)\n\n" ++
    "theorem step_inv (x : St) (hC : C x) (hI : I x) : ∀ y ∈ succs x, I y ∧ Good y :=\n" ++
    "  fun y hy => ⟨by have h := step_good x hC hI y hy; unfold Good at h; exact h,\n" ++
    "    step_good x hC hI y hy⟩\n\n" ++
    s!"theorem good_of (x : St) (hC : C x) (hI : I x) : Good x := by\n  {openSt}\n  all_goals grind\n\n" ++
    "set_option maxRecDepth 1000000 in\n" ++
    s!"theorem init_eq : {pre}.evA (fun _ => none) {pre}.init = (inits.map enc, false) := by kernel_rfl\n\n" ++
    String.join (chunkIdx.map fun k =>
      s!"set_option maxRecDepth 100000 in\ntheorem init_inv{k} : ∀ x ∈ inits{k}, C x ∧ I x := by decide +kernel\n\n") ++
    "theorem init_inv : ∀ x ∈ inits, C x ∧ I x := by\n" ++
    "  simp only [inits, List.append_assoc, List.forall_mem_append]\n" ++
    s!"  exact {andTree (chunkIdx.map (s!"init_inv{·}"))}\n\n" ++
    s!"/-- **The shallow model** with its equations and verification conditions. -/\n" ++
    s!"def shallow : ShallowCert {pre} where\n" ++
    "  St := St\n  enc := enc\n  C := C\n  decC := inferInstance\n  I := I\n  Good := Good\n" ++
    "  inits := inits\n  succs := succs\n  noStepCons := rfl\n  noStepProps := rfl\n" ++ assumes ++
    "  init_eq := init_eq\n  inits_ne := by decide\n  stateIn_eq := stateIn_eq\n  next_eq := next_eq\n" ++
    "  holds := holds\n  quiet := fun _ _ _ => ShallowCert.quiet_of_deadlock rfl _\n" ++
    "  init_inv := init_inv\n  good_of := good_of\n  step_inv := step_inv\n\n" ++
    s!"/-- **`{model}` of `{fileName}` is safe under its constraint**, by its `inductive` invariant. -/\n" ++
    s!"theorem safe : ElabSafeC {tree} \"{model}\" := ⟨{pre}, model_elab, shallow.safeC⟩\n\n" ++
    s!"end {ns}\n\n#print axioms {ns}.safe\n"
  return { model := modelSrc, shallow := shallowSrc, safe := safeSrc }

def main (args : List String) : IO UInt32 := do
  let [fileName, model, dir] := args
    | IO.eprintln "usage: proofcert_shallow FILE MODEL DIR"; return 2
  let some (treeMod, tree, file) := files.lookup fileName
    | IO.eprintln s!"no tree for {fileName}"; return 2
  match moduleOf file treeMod tree s!"specs/{fileName}.spock" model dir with
  | .error e => IO.eprintln e; return 1
  | .ok o =>
    IO.FS.createDirAll dir
    IO.FS.writeFile s!"{dir}/Model.lean" o.model
    IO.FS.writeFile s!"{dir}/Shallow.lean" o.shallow
    IO.FS.writeFile s!"{dir}/Safe.lean" o.safe
    return 0
