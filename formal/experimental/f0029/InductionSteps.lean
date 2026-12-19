import InductionClaims

namespace F0029.Induction.Columns
open Machine TypedTLA

partial def resultTerm : Cell → String
  | .checked r | .predicate r _ => r
  | .arithmetic z => app "Raw.literal" z
  | .write m k v _ =>
    "(updR " ++ resultTerm m ++ " " ++ app "EvalRes.ok" k.raw ++ " " ++ resultTerm v ++ ")"
  | .choice p a b => "(iteR " ++ boolR p ++ " " ++ resultTerm a ++ " " ++ resultTerm b ++ ")"
  | .pair a b => app "pairR" (resultTerm a) (resultTerm b)
  | .table vs =>
    let rows := vs.foldr (fun (k,v) tail =>
      "(pushRow " ++ k.raw ++ " " ++ resultTerm v ++ " " ++ tail ++ ")") "(some [])"
    app "finishRows" rows
  | v => app "EvalRes.ok" v.raw

/-- Bind each fallible expression only in the proof of its enabled return.
The step equation still contains the original, possibly failing evaluation. -/
partial def discharge : Cell → Cell → StateM Code Cell
  | schema, .write _ _ _ post => discharge schema post
  | .pair l r, .pair a b => return .pair (← discharge l a) (← discharge r b)
  | .table xs, .table vs => return .table (← vs.mapM fun (k,v) => do
      pure (k, ← discharge ((xs.lookup k).getD v) v))
  | .number _, .value v => do
    let i := toString (← get).length
    let z := "integer" ++ i
    modify (· ++ ["obtain ⟨" ++ z ++ ", rfl, within" ++ i ++ "⟩ : ∃ i, " ++ v ++
      " = Val.int i ∧ fits i := by\n    revert p\n    simp only [inv, and_imp]\n" ++
      "    intros\n    apply typed_draw drawnMem\n    · assumption\n" ++
      "    all_goals simp [fits]"])
    return .number z
  | _, .arithmetic z => do
    -- Only bind the mathematical result after proving that the source
    -- operation succeeds for every enabled input, including its endpoints.
    let eq := "within" ++ toString (← get).length
    modify (· ++ ["have " ++ eq ++ " : fits " ++ z ++ " := by\n" ++
      "    simp only [fits, dom, inv, int_mem_range, Val.int.injEq, " ++
      "decide_eq_true_eq, Bool.and_eq_true] at *\n    first | omega | simp_all <;> try omega",
      "rw [literal_ok " ++ eq ++ "]"])
    return .number z
  | _, .checked r => do
    let i := toString (← get).length
    let name := "result" ++ i
    let eq := "success" ++ i
    modify (· ++ ["obtain ⟨" ++ name ++ ", " ++ eq ++ "⟩ : ∃ v, " ++ r ++
      " = .ok v := by\n    first\n" ++
      "    | (apply subTotal; · simp only [inv] at p; solve_by_elim -constructor only [p, And.left, And.right]\n" ++
      "       decide +kernel)\n" ++
      "    | simp_all [inv, addLiteral, Raw.literal]",
      "rw [" ++ eq ++ "]"])
    return .value name
  | _, v => return v

structure TreeProof where
  raw : String
  proof : Code
  lemmas : Code := []
  count : Nat := 0

def both (a b : TreeProof) : TreeProof :=
  ⟨app "together" a.raw b.raw,["apply AllResults.both"] ++ a.proof ++ b.proof,
    a.lemmas ++ b.lemmas,a.count+b.count⟩

def simplify :=
  "  simp only [pickValue, pushOk, finishOk, pairR_ok, andOk, orOk, bothOk, negateOk]"

def equations (safety : Bool) (key lhs : String) (tree : TreeProof) (hyps := "") : Code :=
  let decl := "theorem " ++ key
  let intro := if safety then [(if hyps.isEmpty then "" else "@[simp] ") ++ decl ++ "_eq (x : Row) : " ++ lhs ++ " = " ++ tree.raw ++ " := by kernel_rfl"] else []
  let assertion := if safety then "(fun _ => True)" else "cols.valid"
  let proof := if safety then "_total" else "_ok"
  intro ++ [decl ++ proof ++ " (x : Row) (h : dom x) (p : inv x)" ++ hyps ++
      " : AllResults " ++ assertion ++ " (" ++ lhs ++ ") := by\n  rw [" ++ key ++ "_eq]\n" ++
      "  try simp only [pickSet]\n  try\n  " ++ simplify ++ "\n  " ++
      String.intercalate "\n  " tree.proof]

-- Once the post-row has been stated, expose the input fields as locals.
-- This keeps the simplifier from repeatedly reducing long projection chains.
def nameFields (row : Cell) : String :=
  let width := (types row).length
  if width < 2 then "" else
    let names := (List.range width).map fun i => "col" ++ toString i
    "rcases x with ⟨" ++ String.intercalate ", " names ++ "⟩; "

def drawDomain (n : Nat) (ρ : Env) (d : Machine.Term) : Build Cell := do
  match d with
  | .insert .. | .singleton .. =>
    let .ok (.set vs) := fixed n ρ d | throw "open literal draw"
    return .range (← (sortVals vs).mapM Key.ofVal)
  | _ => symbolic n ρ d

partial def transition (safety : Bool) (n : Nat) (row : Cell) (ρ : Env) (path : List Bool)
    (act : Machine.Step) (picks : List (Nat × Key) := []) (inSubset := false) : Build TreeProof := do
  match act with
  | .give e =>
    let post ← symbolic n ρ e
    let (result,checks) := (discharge row post).run []
    let next := tuple result.fields
    let prep := if checks.isEmpty then [] else checks ++ ["try simp only [pairR_ok, updR_ok, pushOk, finishOk]"]
    return ⟨app "retR" (resultTerm post),prep ++
      (if safety then ["exact AllResults.give trivial"] else
      ["refine giveRow cols " ++ next ++ " ?_ ?_",
       "· change dom " ++ next ++ "; prove_domain h",
       "· change inv " ++ next ++ "; " ++ nameFields row ++
         (if inSubset then "prove_subset p subsetOK" else "prove_invariant")]),[],1⟩
  | .require a b =>
    -- The full advance_eq still checks the disabled branch against Step.run.
    if let .ok (.bool false) := fixed n ρ a then
      return ⟨"([],false)",["exact AllResults.empty"],[],0⟩
    let (r,_) ← (← symbolic n ρ a).test
    let sub ← transition safety n row ρ path b picks inSubset
    return {sub with raw := app "reqR" r sub.raw, proof := ["apply AllResults.guard","intro guardOK"] ++ sub.proof}
  | .call _ x _ a b | .letVal x a b =>
    transition safety n row ((x,← symbolic n ρ a)::ρ) path b picks inSubset
  | .either a b =>
    return both (← transition safety n row ρ (path ++ [false]) a picks inSubset)
      (← transition safety n row ρ (path ++ [true]) b picks inSubset)
  | .over x (.power e) body =>
    if inSubset then throw "nested powerset draw"
    let xs ← (← symbolic n ρ e).items
    let key := suffixId "subset" path ++ String.join (picks.map fun (j,_) => "_" ++ toString j)
    let defn := "def " ++ key ++ " (x : Row) := drawAfter checked " ++ toString path ++
      " " ++ list (picks.map fun (_,k) => k.raw) ++ " (encode x)"
    let child ← transition safety n row ((x,.symbolicSet "ys")::ρ) path body picks true
    let eq := "@[simp] theorem " ++ key ++ "_spec (x : Row) (ys : List Val) : " ++
      key ++ " x (.set ys) = " ++ child.raw ++ " := by kernel_rfl"
    let raw := "(collect (" ++ key ++ " x) (sortVals (powersetVals (canonSet " ++ xs ++ "))))"
    let pre := ["apply overSubsets", "intro ys subsetOK", "rw [" ++ key ++ "_spec]",
      "try simp only [pickSet]", "try\n    " ++ simplify]
    return {child with
      raw, proof := pre ++ child.proof
      lemmas := child.lemmas ++ (if safety then [defn,eq] else [])}
  | .over x d body =>
    match ← drawDomain n ρ d with
    | .range ks =>
      let mut acc : TreeProof := ⟨"([],false)",["exact AllResults.empty"],[],0⟩
      for (i,j) in ks.zipIdx.reverse do
        acc := both (← transition safety n row ((x,.elt i)::ρ) path body
          (picks ++ [(j,i)]) inSubset) acc
      return acc
    | .symbolicSet s =>
      let arg := "drawn" ++ toString ρ.length
      let child ← transition safety n row ((x,.value arg)::ρ) path body picks inSubset
      let raw := "(collect (fun " ++ arg ++ " => " ++ child.raw ++ ") (sortVals " ++ s ++ "))"
      let pre := ["apply AllResults.over", "intro " ++ arg ++ " drawnMem",
        "rw [mem_sortVals] at drawnMem"]
      return {child with raw, proof := pre ++ child.proof}
    | .set s m =>
      let key := suffixId "draw" path
      let defn := "def " ++ key ++ " (x : Row) := stepAt checked " ++ toString path ++ " (encode x)"
      let raw := app "collect" (app key "x") (app "sortVals" s)
      let mut ls := if safety then [defn] else []
      let mut proof := ["refine boundedStep " ++ domainProof row s m ++ " ?_",
        "simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, forall_const, _root_.and_true]"]
      let mut total := 0
      for i in List.range m do
        let child ← transition safety n row ((x,.elt (.atom i))::ρ) path body picks inSubset
        let name := key ++ toString i
        let lhs := key ++ " x " ++ atom i
        let hyp := " (member : " ++ atom i ++ " ∈ " ++ s ++ ")"
        ls := ls ++ child.lemmas ++ equations safety name lhs child hyp
        if i + 1 < m then proof := proof ++ ["apply And.intro"]
        proof := proof ++ ["exact " ++ name ++ (if safety then "_total" else "_ok") ++ " x h p"]
        total := total + child.count
      return ⟨raw,proof,ls,total⟩
    | _ => throw "unsupported action binder"

def actions (safety : Bool) (c : Checked g name) : Build (Code × Nat) := do
  let row ← stateColumns c
  let tree ← transition safety c.source.size row [("self",row)] [] c.source.plan.next
  return (tree.lemmas ++ equations safety "advance" "checked.source.successors (encode x)" tree,tree.count)

end F0029.Induction.Columns
