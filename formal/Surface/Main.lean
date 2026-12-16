import Surface
import Surface.Check.StaticTest
import Surface.Check.Contracts

open Lean (Json)

/-- `surface roundtrip FILE`: for every line of `ast_dump` output in FILE, decode it and encode
it back, and check the result equals the input. Prints a summary; exits 1 on any mismatch. -/
def roundtrip (path : String) : IO UInt32 := do
  let lines := (← IO.FS.lines path).filter (· ≠ "")
  let mut ok := 0
  let mut bad := 0
  let mut files := 0
  for line in lines do
    match Json.parse line with
    | .error e => IO.eprintln s!"parse: {e}"; bad := bad + 1
    | .ok j =>
      if (j.getObjVal? "error").isOk then
        IO.eprintln s!"skip (Rust error): {(j.getObjVal? "entry").toOption.map (·.compress)}"
        continue
      match Surface.decodeGraph j with
      | .error e =>
        IO.eprintln s!"decode {(j.getObjVal? "entry").toOption.map (·.compress)}: {e}"; bad := bad + 1
      | .ok g =>
        files := files + g.files.length
        if (Surface.encGraph g).compress == j.compress then ok := ok + 1
        else
          IO.eprintln s!"mismatch {g.entry}"; bad := bad + 1
  IO.println s!"entries: {ok} round-trip, {bad} fail; files decoded: {files}"
  return if bad == 0 then 0 else 1

/-- `surface d0 FILE`: for every model of every entry, compare `check`'s verdict with
`lower.rs`'s (D0). Fails when `lower.rs` accepts a model `check` rejects; a model only `check`
accepts is reported and allowed (`check` omits checks that only reject, see `Surface.Check`).
Also fails when fewer than `min` models were compared, so an empty or broken dump cannot pass. -/
def d0 (path : String) (min : Nat) : IO UInt32 := do
  let lines := (← IO.FS.lines path).filter (· ≠ "")
  let mut agree := 0
  let mut wider := 0
  let mut bad := 0
  let mut sameMsg := 0
  let mut rejects := 0
  let mut skipped := 0
  for line in lines do
    let .ok j := Json.parse line | IO.eprintln "parse error"; bad := bad + 1
    if (j.getObjVal? "error").isOk then skipped := skipped + 1; continue
    match Surface.decodeGraph j with
    | .error e => IO.eprintln s!"decode: {e}"; bad := bad + 1
    | .ok g =>
      for (m, rust) in g.lowered do
        let lean := Surface.Check.checkStatic g m
        match rust, lean with
        | none, .ok _ => agree := agree + 1
        | some r, .error d =>
          agree := agree + 1
          rejects := rejects + 1
          if r == d.msg then sameMsg := sameMsg + 1
          else IO.println s!"msg {g.entry} {m}: lower.rs: {r} | check: {d.msg}"
        | some r, .ok _ =>
          IO.println s!"wider {g.entry} {m}: lower.rs rejects: {r}"; wider := wider + 1
        | none, .error d =>
          let file := d.file.getD g.entry
          IO.println s!"D0 {g.entry} {m}: check rejects at {file}:{d.span.lo}: {d.msg}"; bad := bad + 1
  IO.println s!"models: {agree} agree ({rejects} rejected by both, {sameMsg} with the same first message), {wider} accepted only by check, {bad} rejected only by check (D0 failures); {skipped} entries the parser rejected"
  let total := agree + wider + bad
  if total < min then
    IO.println s!"FAIL: {total} models compared, expected at least {min}"
    return 1
  return if bad == 0 then 0 else 1

/-- `surface why FILE`: `check`'s verdict, with the error's position, for every model. -/
def why (path : String) : IO UInt32 := do
  for line in (← IO.FS.lines path).filter (· ≠ "") do
    let .ok j := Json.parse line | continue
    let .ok g := Surface.decodeGraph j | continue
    for (m, _) in g.lowered do
      match Surface.Check.checkStatic g m with
      | .ok _ => IO.println s!"{g.entry} {m}: ok"
      | .error d => IO.println s!"{g.entry} {m}: {d.file.getD g.entry}:{d.span.lo}-{d.span.hi}: {d.msg}"
  return 0

/-- `surface d05 FILE` (from `ast_dump --types`): for every model both accept, the share of
expressions whose type `check` gives is a type `lower.rs` gives the IR at the same span (D0.5,
a diagnostic). Prints the first differences. Fails on any difference, on an entry that does not
decode, a model `check` rejects or one without `types`, or fewer than `min` matched expressions. -/
def d05 (path : String) (min : Nat) : IO UInt32 := do
  let mut same := 0
  let mut differ := 0
  let mut unseen := 0
  let mut shown := 0
  let mut unseenShown := 0
  let mut broken := 0
  for line in (← IO.FS.lines path).filter (· ≠ "") do
    let .ok j := Json.parse line | broken := broken + 1
    if (j.getObjVal? "error").isOk then continue
    let .ok g := Surface.decodeGraph j | broken := broken + 1
    for (m, rust) in g.lowered do
      if rust.isSome then continue
      let .ok st := Surface.Check.checkStatic g m (record := true) | broken := broken + 1
      let .ok rs := (j.getObjValD "types").getObjValD m |>.getArr? | broken := broken + 1
      let mut ir : Std.HashMap (String × Nat × Nat) (List String) := {}
      for r in rs do
        let .ok a := r.getArr? | continue
        let key := ((a[0]!.getStr?.toOption.getD ""), (a[1]!.getNat?.toOption.getD 0), (a[2]!.getNat?.toOption.getD 0))
        ir := ir.insert key ((a[3]!.getStr?.toOption.getD "") :: ir.getD key [])
      let mut seen : Std.HashSet (String × Nat × Nat × String) := {}
      for (f, lo, hi, t) in Surface.Check.typedText st do
        if seen.contains (f, lo, hi, t) then continue
        seen := seen.insert (f, lo, hi, t)
        match ir.get? (f, lo, hi) with
        | none =>
          unseen := unseen + 1
          if unseenShown < 400 then
            unseenShown := unseenShown + 1
            IO.eprintln s!"unseen {f}:{lo}-{hi} {t}"
        | some ts =>
          if ts.contains t then same := same + 1
          else
            differ := differ + 1
            if shown < 40 then
              shown := shown + 1
              IO.println s!"type {f}:{lo}-{hi} ({m}): check {t}, lower.rs {ts}"
  IO.println s!"expressions: {same} same type, {differ} different, {unseen} with no IR expression at that span; {broken} entries or models not compared"
  if same < min then
    IO.println s!"FAIL: {same} matched expressions, expected at least {min}"
  return if differ == 0 && broken == 0 && same ≥ min then 0 else 1

/-- `surface rewrite FILE` (from `ast_dump --rewritten`): for every entry, Lean's rewrites of
the parser's tree (`Pure.desugar`, then `Effects.lift`) against Rust's (`lift_effect_traits`),
encoded and compared as JSON. Where Rust's desugar errs, it lifts the file as written, and so
does this. Fails on any difference, on an entry that doesn't decode, or on fewer than `min`
entries that some rewrite changes. -/
def rewrite (path : String) (min : Nat) : IO UInt32 := do
  let mut same := 0
  let mut changed := 0
  let mut bad := 0
  for line in (← IO.FS.lines path).filter (· ≠ "") do
    let .ok j := Json.parse line | bad := bad + 1
    if (j.getObjVal? "error").isOk then continue
    let .ok g := Surface.decodeGraph j | IO.println "decode error"; bad := bad + 1
    let some entry := g.files.head? | bad := bad + 1
    let .ok rust := j.getObjVal? "rewritten" | IO.println s!"{g.entry}: no `rewritten` (ast_dump --rewritten)"; bad := bad + 1
    let pure := ((Surface.Pure.desugar entry.ast).toOption.bind id).getD entry.ast
    let lean := match Surface.Pure.desugar entry.ast, Surface.Effects.lift pure with
      | .ok none, none | .error _, none => Json.null
      | _, some f => Surface.encFile f
      | _, none => Surface.encFile pure
    if rust.compress == lean.compress then
      same := same + 1
      if !rust.isNull then changed := changed + 1
    else
      bad := bad + 1
      IO.println s!"rewrite {g.entry}: Lean's tree differs from Rust's"
  IO.println s!"entries: {same} same ({changed} rewritten), {bad} differ or not compared"
  if changed < min then IO.println s!"FAIL: {changed} rewritten entries, expected at least {min}"
  return if bad == 0 && changed ≥ min then 0 else 1

/-- `surface mono FILE`: for every model `check` accepts, what it records inside monomorphised
and desugar-written bodies (`St.monoTy`): the function instances, how many types, and the keys
where two expressions at one span have different types. A diagnostic for the typed translator. -/
def mono (path : String) : IO UInt32 := do
  for line in (← IO.FS.lines path).filter (· ≠ "") do
    let .ok j := Json.parse line | continue
    let .ok g := Surface.decodeGraph j | continue
    for (m, _) in g.lowered do
      let .ok st := Surface.Check.checkStatic g m (record := true) | continue
      if st.monoTy.isEmpty then continue
      let fns := (st.monoTy.toList.map (·.1.1)).eraseDups
      IO.println s!"{g.entry} {m}: {st.monoTy.size} types, {st.monoRes.size} names, {st.monoPat.size} patterns, {st.monoClash.size} clashes in {fns.length} instances"
      for f in fns do IO.println s!"  {f}"
      for (k, u, lo, hi) in st.monoClash.toList do IO.println s!"  clash {k} unit {u} {lo}-{hi}"
  return 0

/-- F0026 contract differential on one raw ast_dump graph. -/
def contracts (path model : String) (args : List String) : IO UInt32 := do
  let args := args.map fun
    | "--experimental-contract-feasibility" => "--contract-feasibility"
    | "--experimental-contract-provider" => "--contract-provider"
    | arg => arg
  let provider := args.contains "--contract-provider"
  let flags := args.erase "--contract-provider"
  if provider && !flags.contains "--contract-feasibility" then
    IO.eprintln "--contract-provider requires --contract-feasibility"
    return 2
  let (enabled, limit) ← match flags with
    | [] => pure (false, 256)
    | ["--contract-feasibility"] => pure (true, 256)
    | ["--contract-feasibility", "--contract-limit", n] =>
      pure (true, n.toNat?.getD 257)
    | _ => return 2
  let .ok j := Json.parse (← IO.FS.readFile path) | return 2
  let .ok g := Surface.decodeGraph j | return 2
  Surface.Check.Contracts.check g model enabled provider limit

def main : List String → IO UInt32
  | "contracts" :: path :: model :: args => contracts path model args
  | ["mono", path] => mono path
  | ["rewrite", path] => rewrite path 0
  | ["rewrite", path, min] => rewrite path min.toNat!
  | ["roundtrip", path] => roundtrip path
  | ["d0", path] => d0 path 1
  | ["d0", path, min] => d0 path min.toNat!
  | ["why", path] => why path
  | ["d05", path] => d05 path 1
  | ["d05", path, min] => d05 path min.toNat!
  | _ => do IO.eprintln "usage: surface (roundtrip | why) AST_JSONL | surface (d0 | d05) AST_JSONL [MIN] | surface contracts GRAPH MODEL [--contract-feasibility [--contract-provider] [--contract-limit N]]"; return 2
