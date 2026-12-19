import Surface.Check.Expr

/-!
# Declarations, models and temporal formulas (F0019 S2)

The passes of `Lowerer::run`, in its order, and the model: `lower_model`, `temporal`,
`fairness`, `refinement`. `checkModel` is the entry point: whether `lower.rs` would accept the
graph's entry file with the named model, every constant bound.
-/

namespace Surface.Check
open Surface

/-! ## Units and the model -/

def _root_.Surface.ModulePath.text (m : ModulePath) : String := "/".intercalate ((m.dirs ++ [m.file]).map (·.text))

def _root_.Surface.UseItem.name (u : UseItem) : Ident := u.alias.getD u.module.file

def uses (f : File) : List UseItem := f.items.filterMap fun | .use u => some u | _ => none

/-- `file_has_unbound_params`: a file leaves a type or a constant to a model. -/
def hasUnboundParams (f : File) : Bool :=
  f.items.any fun
    | .type t => match t.def_ with | .atoms => true | _ => false
    | .const c => c.value.isNone
    | _ => false

/-- `units`: the entry, and a unit for each `use`, in its file and in the files it uses. A
`use` without givens of a file that leaves nothing to a model is shared across the graph, named
by its module (`lock::`); any other is named by the path of `use`s to it. Only `use m;` and
`use m as n;` are mirrored: item, list and glob imports are outside the Lean surface checker. -/
def mkUnits (entry : File) (g : Graph) : Except Diag (Array SrcUnit) := do
  let mut units : Array SrcUnit := #[⟨entry, g.entry, "", none, []⟩]
  let mut shared : List (String × Nat) := []
  let mut next := 0
  -- One round per unit; a unit is pushed for a `use` of a file not yet shared, so the rounds
  -- end within `checkDepth` for any model (a deeper chain of unshared uses is an error).
  for _ in [0:checkDepth] do
    if next ≥ units.size then break
    let parent := next
    next := next + 1
    for u in uses units[parent]!.file do
      let some src := g.files.tail.find? (·.module == some u.module.text)
        | throw { file := some units[parent]!.path, span := u.module.span,
                  msg := s!"internal error: `use {u.module.text}` wasn't read with the file using it" }
      unless u.imports matches .path do
        throw { file := some units[parent]!.path, span := u.span,
                msg := "item, list and glob imports are outside the Lean surface checker" }
      let shareable := u.givens.isEmpty && !hasUnboundParams src.ast
      let child ← match shareable, shared.lookup src.path with
        | true, some c => pure c
        | _, _ =>
          let c := units.size
          let pre := if shareable then "::".intercalate ((u.module.dirs ++ [u.module.file]).map (·.text)) ++ "::"
                     else units[parent]!.pre ++ u.name.text ++ "::"
          if shareable then shared := (src.path, c) :: shared
          units := units.push ⟨src.ast, src.path, pre, some (u, parent), []⟩
          pure c
      let name := u.name
      if (units[parent]!.uses.lookup name.text).isSome then
        throw { file := some units[parent]!.path, span := name.span,
                msg := s!"this file uses a file as {name.text} twice; name one `as` another" }
      units := units.modify parent fun p => { p with uses := p.uses ++ [(name.text, child)] }
  if next < units.size then
    throw { span := default, msg := "check: more than checkDepth units of files" }
  return units

def modelKey : ModelEntry → String
  | .atoms ty _ _ => s!"atoms {ty.text}"
  | .type t _ _ _ => s!"type {pathText t}"
  | .const n _ _ => s!"const {n.text}"
  | .set k _ _ => s!"set {k.text}"
  | .spec .. => "spec"
  | .refines .. => "refines"

def duplicateEntry : ModelEntry → Diag
  | .atoms ty _ _ => { span := ty.span, msg := s!"the model gives {ty.text} atoms twice" }
  | .type t _ _ _ => { span := t.span, msg := s!"the model binds {pathText t} twice" }
  | .const n _ _ => { span := n.span, msg := s!"the model gives {n.text} twice" }
  | .set k _ _ => { span := k.span, msg := s!"{k.text} is set twice" }
  | .spec _ sp => { span := sp, msg := "spec is set twice" }
  | .refines _ sp => { span := sp, msg := "refines is set twice" }

/-- `resolve_model`: the model, with its `..base` chain merged, a child's entries winning. -/
def resolveModel (f : File) (model : String) : Except Diag ResolvedModel := do
  let models := f.items.filterMap fun | .model m => some m | _ => none
  let mut seen : List String := []
  for m in models do
    if seen.contains m.name.text then
      throw { span := m.name.span, msg := s!"model {m.name.text} is declared twice" }
    seen := m.name.text :: seen
  let some target := models.find? (·.name.text == model)
    | throw { span := default, msg := s!"no model named {model}" }
  let mut chain := [target]
  let mut cur := target
  let mut loopDone := false
  for _ in [0:checkDepth] do
    match cur.base with
    | none => do loopDone := true; break
    | some b =>
      let some parent := models.find? (·.name.text == b.text)
        | throw { span := b.span, msg := s!"there's no model named {b.text}" }
      if chain.any (·.name.text == parent.name.text) then
        let names := " -> ".intercalate ((chain ++ [parent]).map (·.name.text))
        throw { span := b.span, msg := s!"models can't inherit in a cycle: {names}" }
      chain := chain ++ [parent]
      cur := parent
  unless loopDone do throw { span := default, msg := "check: a loop ran past checkDepth rounds" }
  let mut entries : Array ModelEntry := #[]
  let mut slots : List (String × Nat) := []
  for item in chain.reverse do
    let mut own : List String := []
    for e in item.entries do
      if own.contains (modelKey e) then throw (duplicateEntry e)
      own := modelKey e :: own
    if own.contains "spec" then
      for k in ["init", "next", "fairness"] do
        if !own.contains s!"set {k}" then
          if let some pos := slots.lookup s!"set {k}" then
            entries := entries.eraseIdx! pos
            slots := (slots.filter (·.1 != s!"set {k}")).map fun (key, v) => (key, if v > pos then v - 1 else v)
    for e in item.entries do
      match slots.lookup (modelKey e) with
      | some pos => entries := entries.set! pos e
      | none =>
        slots := slots ++ [(modelKey e, entries.size)]
        entries := entries.push e
  return ⟨target.name, target.span, entries.toList⟩

/-! ## Declarations -/

def modelHasInductive : M Bool := do
  return (← get).model.entries.any fun | .set k _ _ => k.text == "inductive" | _ => false

def declareTypeName (name : Ident) (d : TypeName) : M Unit := do
  if builtinTypes.contains name.text then err name.span s!"{name.text} is a built-in type"
  let key ← q name.text
  if (← get).names.contains key then err name.span s!"type {name.text} is declared twice"
  modify fun s => { s with names := s.names.insert key d }

def pushType (d : TypeDef) : M Nat := do
  let id := (← get).types.size
  modify fun s => { s with types := s.types.push d, typeUnits := s.typeUnits.push s.cur }
  return id

/-- `given_type`: the type the current unit's `use` gives for its abstract type. -/
def givenType (name : Ident) : M (TypeExpr × Nat) := do
  let some (u, parent) := (← unit).used | err name.span "internal: not a used unit"
  for g in u.givens do
    if let .type n t _ := g then
      if n.text == name.text then return (t, parent)
  throw { file := some (← get).units[parent]!.path, span := u.span,
          msg := s!"use {u.name.text} needs `type {name.text} = ..;`: {u.module.text}.spock leaves the type to a model" }

def givenConst (name : Ident) : M (Expr × Nat) := do
  let some (u, parent) := (← unit).used | err name.span "internal: not a used unit"
  for g in u.givens do
    if let .const n v _ := g then
      if n.text == name.text then return (v, parent)
  throw { file := some (← get).units[parent]!.path, span := u.span,
          msg := s!"use {u.name.text} needs `const {name.text} = ..;`: {u.module.text}.spock leaves the constant to a model" }

/-- A generic struct or type's name and type parameters, each declared once. -/
def declareGeneric (name : Ident) (params : List Ident) : M Unit := do
  let key ← q name.text
  let s ← get
  if s.names.contains key || s.genericStructs.contains key || s.genericTypes.contains key then
    err name.span s!"{key} is declared twice"
  let mut seen : List String := []
  for p in params do
    if seen.contains p.text then err p.span s!"type parameter {p.text} is declared twice"
    seen := p.text :: seen

/-- `declare_types` and `declare_unit_types`. -/
def declareTypes : M Unit := do
  let mut given : List (String × ModelEntry) := []
  for e in (← get).model.entries do
    if let .atoms ty _ _ := e then
      if (given.lookup ty.text).isSome then err ty.span s!"the model gives {ty.text} atoms twice"
      given := given ++ [(ty.text, e)]
  for u in List.range (← get).units.size do
    given ← inUnit u do
      let mut given := given
      for item in (← unit).file.items do
        match item with
        | .struct s =>
          if !s.typeParams.isEmpty then
            declareGeneric s.name s.typeParams
            let cur := (← get).cur
            modify fun st => { st with genericStructs := st.genericStructs.insert (st.units[cur]!.pre ++ s.name.text) (s, cur) }
            continue
          let id ← pushType ⟨← q s.name.text, .struct []⟩
          declareTypeName s.name (.def_ id)
        | .type t =>
          if !t.typeParams.isEmpty then
            declareGeneric t.name t.typeParams
            let cur := (← get).cur
            modify fun st => { st with genericTypes := st.genericTypes.insert (st.units[cur]!.pre ++ t.name.text) (t, cur) }
            continue
          match t.def_ with
          | .alias target => declareTypeName t.name (.alias target (← get).cur)
          | .variant _ =>
            let id ← pushType ⟨← q t.name.text, .variant []⟩
            declareTypeName t.name (.def_ id)
          | .atoms =>
            if (← get).cur != 0 then
              let (te, parent) ← givenType t.name
              declareTypeName t.name (.alias te parent)
            else
              let some (.atoms _ atoms _) := given.lookup t.name.text
                | do
                  let m := (← get).model.name
                  let n := t.name.text
                  if ← modelHasInductive then
                    err m.span s!"model {m.text} leaves type {n} unbound: bind `type {n} = \{a, b};` for `spock check`, or run `spock prove` / `spock check --symbolic`"
                  err m.span s!"model {m.text} needs atoms for {n}: `type {n} = \{a, b};`"
              given := given.filter (·.1 != t.name.text)
              let id ← pushType ⟨← q t.name.text, .atoms (atoms.map (·.text))⟩
              declareTypeName t.name (.def_ id)
              for (a, i) in atoms.zip (List.range atoms.length) do
                modify fun s => { s with atoms := s.atoms.insert a.text ((s.atoms.getD a.text []) ++ [(id, i)]) }
        | _ => pure ()
      return given
  if let some (name, .atoms _ _ sp) := given.head? then
    err sp s!"{name} isn't an abstract type (`type {name};`)"

def isAbstractType (n : String) : Item → Bool
  | .type t => t.name.text == n && (match t.def_ with | .atoms => true | _ => false)
  | _ => false

def isUnboundConst (n : String) : Item → Bool
  | .const c => c.name.text == n && c.value.isNone
  | _ => false

/-- `check_givens`: a `use` gives only abstract types and constants without values, once each. -/
def checkGivens : M Unit := do
  for un in (← get).units do
    let some (u, parent) := un.used | continue
    let mut seen : List String := []
    for g in u.givens do
      let (name, span, ok, what) := match g with
        | .type n _ sp => (n, sp, un.file.items.any (isAbstractType n.text), s!"abstract type {n.text}")
        | .const n _ sp => (n, sp, un.file.items.any (isUnboundConst n.text), s!"constant {n.text} without a value")
      let file := some (← get).units[parent]!.path
      if seen.contains name.text then throw { file, span, msg := s!"this use gives {name.text} twice" }
      seen := name.text :: seen
      unless ok do throw { file, span, msg := s!"{u.module.text}.spock has no {what} to give" }

def declareSpecs : M Unit := do
  for u in List.range (← get).units.size do
    let un := (← get).units[u]!
    for item in un.file.items do
      if let .spec sp := item then
        let key := un.pre ++ sp.name.text
        if (← get).specs.contains key then
          throw { file := some un.path, span := sp.name.span, msg := s!"spec {sp.name.text} is declared twice" }
        modify fun s => { s with specs := s.specs.insert key (sp, u) }

def fields (decls : List FieldDecl) : M (List Field) := do
  let mut out : List Field := []
  for d in decls do
    if out.any (·.name == d.name.text) then err d.name.span s!"field {d.name.text} is declared twice"
    out := out ++ [⟨d.name.text, ← ty d.ty⟩]
  return out

def setKind (id : Nat) (k : DefKind) : M Unit :=
  modify fun s => { s with types := s.types.modify id fun d => { d with kind := k } }

/-- `define_types`: struct fields, variant constructors, and each alias's target. -/
def defineTypes : M Unit := do
  for u in List.range (← get).units.size do
    inUnit u do
      for item in (← unit).file.items do
        match item with
        | .struct s =>
          let some (.def_ id) := (← get).names.get? (← q s.name.text) | continue
          setKind id (.struct (← fields s.fields))
          if u == 0 then
            for field in s.fields do
              if let .mk (.anyTrait ⟨[i], _⟩ []) _ := field.ty then
                modify fun st => { st with plainFields := st.plainFields.insert (id, field.name.text) (.iface i.text) }
        | .type t => if !t.typeParams.isEmpty then continue else match t.def_ with
          | .variant decls =>
            let some (.def_ id) := (← get).names.get? (← q t.name.text) | continue
            let mut ctors : List Ctor := []
            for (d, i) in decls.zip (List.range decls.length) do
              if ctors.any (·.name == d.name.text) then
                err d.name.span s!"{t.name.text} has two constructors {d.name.text}"
              let fs ← match d.payload with
                | .none => pure []
                | .named fs => fields fs
                | .positional ts => (ts.zip (List.range ts.length)).mapM fun (te, j) => do
                    return (⟨toString j, ← ty te⟩ : Field)
              ctors := ctors ++ [⟨d.name.text, fs⟩]
              let key ← q d.name.text
              modify fun s => { s with ctors := s.ctors.insert key ((s.ctors.getD key []) ++ [(id, i)]) }
            setKind id (.variant ctors)
          | .alias _ => let _ ← namedType t.name
          | .atoms => pure ()
        | _ => pure ()

def constItems (f : File) : List ConstItem := f.items.filterMap fun | .const c => some c | _ => none

/-- `declare_consts`: every unit's constants, where their values come from, and their order. -/
def declareConsts (experimental : Bool) : M Unit := do
  let s ← get
  let mainItems := constItems s.units[0]!.file
  let mut given : List (String × Expr) := []
  for e in s.model.entries do
    if let .const n v _ := e then
      let some item := mainItems.find? (·.name.text == n.text) | err n.span s!"there's no constant {n.text}"
      if item.value.isSome then err n.span s!"constant {n.text} has a value already"
      if (given.lookup n.text).isSome then err n.span s!"the model gives {n.text} twice"
      given := given ++ [(n.text, v)]
  let mut defs : Array (String × ConstDef) := #[]
  for u in List.range s.units.size do
    let ds ← inUnit u do
      let mut ds : Array (String × ConstDef) := #[]
      let mut seen : List String := []
      for item in constItems (← unit).file do
        if seen.contains item.name.text then err item.name.span s!"constant {item.name.text} is declared twice"
        seen := item.name.text :: seen
        let d : ConstDef ← match item.value, given.lookup item.name.text with
          | some v, _ => pure ⟨item, u, some v, u, false⟩
          | none, _ =>
            if u != 0 then do
              let (v, parent) ← givenConst item.name
              pure ⟨item, u, some v, parent, false⟩
            else match given.lookup item.name.text with
              | some v => pure ⟨item, u, some v, u, true⟩
              | none => do
                let m := (← get).model.name
                let n := item.name.text
                if ← modelHasInductive then
                  err m.span s!"model {m.text} leaves constant {n} unbound: bind `const {n} = ..;` for `spock check`, or run `spock prove` / `spock check --symbolic`"
                err m.span s!"model {m.text} needs a value for {n}: `const {n} = ..;`"
        ds := ds.push ((← unit).pre ++ item.name.text, d)
      return ds
    defs := defs ++ ds
  -- What each value names, by qualified name, and an order where each uses only earlier ones.
  let keys := defs.map (·.1)
  let deps ← defs.mapM fun (_, d) => do
    let pre := s.units[d.valueUnit]!.pre
    let names := (d.value.map namesIn).getD []
    -- An imported constant may be named through a local module alias.
    let named ← if experimental then inUnit d.valueUnit do
        names.mapM fun name => qualify ⟨(name.splitOn "::").map (⟨·, default⟩), default⟩
      else pure (names.map (pre ++ ·))
    return (List.range keys.size).filter fun j => named.contains keys[j]!
  let mut state : Array (Option Bool) := defs.map fun _ => none
  let mut order : Array Nat := #[]
  for i in List.range defs.size do
    -- An iterative depth-first search.
    let mut stack : List (Nat × Bool) := [(i, false)]
    let mut loopDone := false
    for _ in [0:checkDepth] do
      match stack with
      | [] => do loopDone := true; break
      | (j, done) :: rest =>
        stack := rest
        if done then
          state := state.set! j (some true); order := order.push j
          continue
        match state[j]! with
        | some true => continue
        | some false =>
          let (_, d) := defs[j]!
          throw { file := some s.units[d.unit]!.path, span := d.item.name.span,
                  msg := s!"constant {d.item.name.text} is defined in terms of itself" }
        | none =>
          state := state.set! j (some false)
          -- F0026 consumes the order as an initialization schedule. Visit
          -- dependencies before the finish marker. Preserve the ordinary
          -- checker's declaration and diagnostic order outside the pilot.
          let children := deps[j]!.map (·, false)
          stack := if experimental then children ++ ((j, true) :: stack)
                   else (j, true) :: (children ++ stack)
    unless loopDone do throw { span := default, msg := "check: a loop ran past checkDepth rounds" }
  for i in order do
    let (k, d) := defs[i]!
    modify fun s => { s with consts := s.consts.insert k d, constOrder := s.constOrder ++ [k] }

/-- Runs `f`, giving its error instead of failing, as `lower.rs` collects one error for each
constant, function and action. -/
def collect (f : M Unit) : M (Option Diag) :=
  tryCatch (do f; return none) fun d => return some d

/-- `define_consts`: each constant's type, then each value against it; their errors. -/
def defineConsts : M (List Diag) := do
  let mut errors : List Diag := []
  let mut typed : List String := []
  for k in (← get).constOrder do
    let d := (← get).consts.get! k
    match ← collect (do let _ ← inUnit d.unit (constTy k d.item.name.span)) with
    | some e => errors := errors ++ [e]
    | none => typed := typed ++ [k]
  for k in typed do
    let d := (← get).consts.get! k
    let t := (← get).constTys.get! k
    if let some v := d.value then
      if let some e ← collect (inUnit d.valueUnit do
          let _ ← withBody (freshBody (.const d.fromModel)) (expr v (some t))) then
        errors := errors ++ [e]
  return errors

/-- `builtin_head`: an inherent impl on a built-in type or an alias (pure traits). -/
def builtinHead (i : ImplItem) : M Bool := do
  if i.traitPath.isSome then return false
  if implBuiltins.contains i.ty.text then return true
  match (← get).names.get? (← q i.ty.text) with
  | some (.alias ..) => return true
  | _ => return false

/-- An impl stamped out per instance, not declared as written: on a built-in type or an alias,
generic, or of a generic struct. -/
def monoImpl (i : ImplItem) : M Bool := do
  return (← builtinHead i) || !i.typeParams.isEmpty || !i.tyArgs.isEmpty || !i.traitArgs.isEmpty
    || (← get).genericStructs.contains (← q i.ty.text)

/-- `fn_items`: the current unit's functions and actions, with their concrete owner and optional trait. -/
def fnItems : M (List (Option Ident × Option Path × FnItem)) := do
  let mut out := []
  for item in (← unit).file.items do
    match item with
    | .fn f => out := out ++ [(none, none, f)]
    | .impl i =>
      unless ← monoImpl i do out := out ++ i.items.map (some i.ty, i.traitPath, ·)
    | .struct s => if s.typeParams.isEmpty then out := out ++ s.derived.map (some s.name, none, ·)
    | _ => pure ()
  return out

def callableKey (owner : Option Ident) (f : FnItem) (iface : Option Path := none) : M String := do
  if let (some o, some i) := (owner, iface) then
    return s!"{implOwner (← q o.text) (← qualify i)}::{f.name.text}"
  match owner with
  | some o => q s!"{o.text}::{f.name.text}"
  | none => q f.name.text

def declareCallables : M Unit := do
  for u in List.range (← get).units.size do
    inUnit u do
      let mut declaredReturns : Std.HashMap (String × String) TypeExpr := {}
      for item in (← unit).file.items do
        if let .trait t := item then
          if u == 0 && t.keyword == .trait && t.typeParams.isEmpty then
            for method in t.items do
              declaredReturns := declaredReturns.insert (t.name.text, method.name.text) method.ret
        let .impl i := item | continue
        if ← builtinHead i then
          modify fun s => { s with builtinImpls := s.builtinImpls ++ [(u, i)] }
        else if i.traitPath.isNone && (← monoImpl i) then
          let key ← q i.ty.text
          modify fun s => { s with genericImpls := s.genericImpls.insert key ((s.genericImpls.getD key []) ++ [(u, i)]) }
      for (owner, iface, f) in ← fnItems do
        unless f.typeParams.isEmpty do err f.name.span "unsupported generic function"
        let key ← callableKey owner f iface
        if (← get).callables.contains key then err f.name.span s!"{key} is defined twice"
        if let some ⟨[i], _⟩ := iface then
          if let some declared := declaredReturns.get? (i.text, f.name.text) then
            -- Rust records fn_ret_opaque from the impl. Trait actions use the
            -- signature's ret_opaque. Self and the concrete type can differ here.
            let result := if f.kind == .fn then f.ret else declared
            match Opaque.ofType result (.iface i.text) with
            | .none => pure ()
            | shape => modify fun s => { s with plainReturns := s.plainReturns.insert key shape }
        modify fun s => { s with fnDefs := s.fnDefs.insert key (f, u) }
        let formula : Option Bool := match f.ret with
          | .mk (.path p []) _ => match p.segments with
            | [n] => if n.text == "Temporal" then some false else if n.text == "Fairness" then some true else none
            | _ => none
          | _ => none
        if let some fair := formula then
          if f.kind == .action || f.selfParam.isSome || !f.params.isEmpty then
            err f.name.span s!"{f.name.text} returns a formula, so it is a `fn` without parameters"
          let cur := (← get).cur
          modify fun s => { s with callables := s.callables.insert key (.formula f fair cur) }
          continue
        let ownerTy ← owner.mapM namedType
        let mut params : List Ty := []
        if let some sp := f.selfParam then
          let some o := ownerTy | err sp.span "`self` is a parameter of a method, in an `impl`"
          params := [o]
        for p in f.params do
          let .mk _ pt _ := p
          params := params ++ [← withSelfTy ownerTy (ty pt)]
        let ret ← withSelfTy ownerTy (ty f.ret)
        match f.kind with
        | .fn => modify fun s => { s with callables := s.callables.insert key (.fn params ret) }
        | .action =>
          let state := match ret with | .tuple [a, _] => a | t => t
          -- `action m(&self) -> T`: a nondeterministic read of the handler, which leaves it as
          -- it is, so its result is any value (spock's `read` operations).
          let read := f.selfParam.any (·.mode == .borrow)
          -- A plain trait can return its opaque receiver in any component.
          -- Its declared result shape determines dispatch after destructuring.
          if !read && !(← get).plainReturns.contains key && (← structFields state).isNone then
            err f.ret.sp s!"action {f.name.text} must return a state, a struct, or a state and a result: `-> (S, T)`"
          modify fun s => { s with callables := s.callables.insert key (.action params ret) }

/-- `declare_derived` (F0012): a struct's derived fields, which are its methods. -/
def declareDerived : M Unit := do
  for u in List.range (← get).units.size do
    inUnit u do
      for item in (← unit).file.items do
        let .struct s := item | continue
        if s.derived.isEmpty then continue
        let some (.def_ owner) := (← get).names.get? (← q s.name.text) | continue
        for d in s.derived do
          if s.fields.any (·.name.text == d.name.text) then
            err d.name.span s!"{s.name.text} has a stored and a derived field {d.name.text}"
          let key ← callableKey (some s.name) d
          let some (.fn _ ret) := (← get).callables.get? key | err d.name.span s!"{key} is not a function"
          modify fun st => { st with derived := st.derived ++ [(owner, d.name.text, key, ret)] }

def hasTryLet (ss : List Stmt) : Bool :=
  ss.any fun
    | .let_ _ _ (.mk (.try_ _) _) _ => true
    | _ => false

def resultParts (t : Ty) : M (Option (Ty × Ty)) := do
  let .def_ id := t | return none
  let some ("$Result", [a, b]) := (← get).monoOrigin.get? id | return none
  return some (a, b)

/-- One statement in the scoped loop of a Result function with a propagating let. -/
def resultStmt (failure : Ty) (s : Stmt) : M Unit := do
  match s with
  | .let_ (.mk (.path ⟨[x], _⟩) _) none (.mk (.try_ inner) atTry) _ =>
    let v ← expr inner none
    let some (ok, got) ← resultParts v.ty
      | err atTry s!"`?` expected a `Result<_, {← showTy failure}>`, found {← showTy v.ty}"
    if got != failure then err atTry s!"`?` cannot convert error type {← showQ got} to {← showQ failure}"
    bind x.text ok
  | .let_ pat ann e _ =>
    let v ← expr e (← ann.mapM ty)
    letPatternAt checkDepth pat v.ty v.plain
  | .require _ loc | .requireLet _ _ loc => err loc "a function has no guards"

/-- A function-body `let x = e?` exits the enclosing Result function on Err.
Ordinary blocks still reject `?` in other positions. -/
def resultBlock (body : Block) (ret : Ty) : M V := do
  let .mk ss tail sp := body
  unless hasTryLet ss do return ← block body (some ret)
  let some (_, failure) ← resultParts ret | err sp "unsupported `?` outside a Result function"
  scope do
    for s in ss do resultStmt failure s
    expr tail (some ret)

def fnBlock (body : Block) (ret : Ty) : M V :=
  match ret with
  | .def_ _ => resultBlock body ret
  | _ => block body (some ret)

/-- `define_callable`: a function's body against its result, an action's steps. -/
def defineCallable (owner : Option Ident) (iface : Option Path) (f : FnItem) : M Unit := do
  let key ← callableKey owner f iface
  let (params, ctx, isFn, ret) ← match (← get).callables.get? key with
    | some (.fn ps r) => pure (ps, Ctx.fn, true, r)
    | some (.action ps r) => pure (ps, Ctx.action, false, r)
    | _ => return
  let ownerTy ← owner.mapM namedType
  let mut b : Body := { ctx, owner := ownerTy }
  let mut types := params
  if f.selfParam.isSome then
    b := { b with hasSelf := true, selfTy := types.head!, scopes := [[("self", types.head!, .none)]] }
    types := types.tail
  for (.mk n pt _, t) in f.params.zip types do
    if (b.scopes.head!.lookup n.text).isSome then err n.span s!"parameter {n.text} is declared twice"
    b := { b with scopes := [(n.text, t, Opaque.ofType pt) :: b.scopes.head!] }
  modify fun s => { s with within := some key, synthetic := lawCopy owner f }
  withSelfTy ownerTy <| withBody b do
    if isFn then let _ ← fnBlock f.body ret
    else stepBlock f.body ret
  modify fun s => { s with within := none, synthetic := false }

/-- A monomorphised method's body (`drain_pending_mono_bodies`, one body). -/
def defineMono (mb : Pending) : M Unit := do
  let (params, ctx, isFn, ret) ← match (← get).callables.get? mb.key with
    | some (.fn ps r) => pure (ps, Ctx.fn, true, r)
    | some (.action ps r) => pure (ps, Ctx.action, false, r)
    | _ => return
  let f := mb.item
  let mut b : Body := { ctx, owner := some mb.owner }
  let mut types := params
  if f.selfParam.isSome then
    b := { b with hasSelf := true, selfTy := types.head!, scopes := [[("self", types.head!, .none)]] }
    types := types.tail
  for (.mk n pt _, t) in f.params.zip types do
    if (b.scopes.head!.lookup n.text).isSome then err n.span s!"parameter {n.text} is declared twice"
    b := { b with scopes := [(n.text, t, Opaque.ofType pt) :: b.scopes.head!] }
  modify fun s => { s with within := some mb.key, inMono := true, synthetic := lawCopy none f }
  withSelfTy (some mb.owner) <| withBody b do
    if isFn then let _ ← fnBlock f.body ret
    else stepBlock f.body ret
  modify fun s => { s with within := none, inMono := false, synthetic := false }

/-- Checks every queued monomorphised body, and those they queue; their errors. -/
def drainPending : M (List Diag) := do
  let mut errors : List Diag := []
  let mut loopDone := false
  for _ in [0:checkDepth] do
    match (← get).pending with
    | [] => loopDone := true; break
    | mb :: rest =>
      modify fun s => { s with pending := rest }
      if let some e ← collect (inUnit mb.unit (withSubst mb.subst (defineMono mb))) then
        modify fun s => { s with within := none, inMono := false, synthetic := false }
        errors := errors ++ [e]
  unless loopDone do throw { span := default, msg := "check: a loop ran past checkDepth rounds" }
  return errors

def defineCallables : M (List Diag) := do
  let mut errors : List Diag := []
  for u in List.range (← get).units.size do
    let items ← inUnit u fnItems
    for (owner, iface, f) in items do
      if let some e ← collect (inUnit u (defineCallable owner iface f)) then
        modify fun s => { s with within := none, inMono := false, synthetic := false }
        errors := errors ++ [e]
  return errors ++ (← drainPending)

/-- The first of `errors` in the order `lower.rs` sorts them: by file, then position. -/
def firstError (errors : List Diag) : M (Option Diag) := do
  let s ← get
  let mut files : List String := []
  for u in s.units do
    if !files.contains u.path then files := files ++ [u.path]
  let key (d : Diag) : Nat × Nat × Nat :=
    (((d.file.bind fun f => files.findIdx? (· == f))).getD 0, d.span.lo, d.span.hi)
  let less (a b : Nat × Nat × Nat) : Bool :=
    a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
  return errors.foldl (fun best d => match best with
    | none => some d
    | some b => if less (key d) (key b) then some d else some b) none

/-! ## Temporal formulas -/

/-- The shape of a lowered `ir::Temporal`, enough for the checks `lower.rs` makes on it. -/
inductive T where
  | state (closed : Bool)
  | step
  | always (p : T)
  | eventually (p : T)
  | leadsTo (p q : T)
  | not (p : T)
  | and (ps : List T)
  | or (ps : List T)
  | implies (p q : T)
  | all (p : T)
  | any (p : T)
  | branch
  | past
  | prob
  /-- A fairness, as `fairness_property` writes it. -/
  | fair
  deriving Inhabited

instance : Inhabited Arg := ⟨.mk none default⟩
def _root_.Surface.Arg.value : Arg → Expr | .mk _ v => v

def blockTail : Block → Expr | .mk _ t _ => t

def T.isBranch : T → Bool | .branch => true | _ => false
def T.isPast : T → Bool | .past => true | _ => false

def T.subformulas : T → List T
  | t@(.always p) | t@(.eventually p) | t@(.not p) | t@(.all p) | t@(.any p) => t :: p.subformulas
  | t@(.leadsTo p q) | t@(.implies p q) => t :: p.subformulas ++ q.subformulas
  | t@(.and ps) | t@(.or ps) => t :: ps.flatMap T.subformulas
  | t => [t]

/-- `branching::state_formula`. -/
def stateFormulaAt (fuel : Nat) (t : T) (span : Span) : M Unit := do
  let fuel + 1 := fuel | err span "check: formula nests deeper than checkDepth"
  match t with
  | .branch | .state true => pure ()
  | .not p | .always p => stateFormulaAt fuel p span
  | .implies p q => stateFormulaAt fuel p span; stateFormulaAt fuel q span
  | .and ps | .or ps =>
    if ps.isEmpty then err span "expected a nonempty branching-time formula"
    for p in ps do stateFormulaAt fuel p span
  | .step => err span "a branching-time formula takes a predicate of one state, not a step"
  | _ => err span "a branching-time operator needs a state predicate or a branching-time formula"

def stateFormula (t : T) (span : Span) : M Unit := stateFormulaAt checkDepth t span

/-- `history::predicate`. -/
def historyPredicateAt (fuel : Nat) (t : T) (span : Span) : M Unit := do
  let fuel + 1 := fuel | err span "check: formula nests deeper than checkDepth"
  match t with
  | .past | .state true => pure ()
  | .not p => historyPredicateAt fuel p span
  | .implies p q => historyPredicateAt fuel p span; historyPredicateAt fuel q span
  | .and ps | .or ps =>
    if ps.isEmpty then err span "expected a history predicate"
    for p in ps do historyPredicateAt fuel p span
  | _ => err span "a history predicate takes only closed state predicates and past-time operators"

def historyPredicate (t : T) (span : Span) : M Unit := historyPredicateAt checkDepth t span

def branchingOp (name : String) (changes : Option Nat) (span : Span) : M Bool := do
  match name with
  | "possibly" | "possibly_fair" | "always_branch" | "inevitably" => return true
  | "always" => return changes.isSome
  | "potentially_always" | "possibly_next" =>
    if changes.isSome then err span s!"within(k) does not bound {name}"
    return true
  | _ => return false

def historyOp (name : String) : Option Bool :=
  match name with
  | "once" | "historically" | "previously" | "weak_previously" | "prev_distinct" => some false
  | "since" => some true
  | _ => none

/-- `captures`: the enclosing locals `body` may use, outermost first. -/
def captures (body : Expr) : M (List (String × Ty × Opaque)) := do
  let names := namesIn body
  let mut out : List (String × Ty × Opaque) := []
  for sc in (← get).body.scopes.reverse do
    for (n, t) in sc.reverse do
      if names.contains n then out := (out.filter (·.1 != n)) ++ [(n, t)]
  return out

/-- `lift_fn`: a closure over states, as a function. -/
def liftFn (params : List Param) (body : Expr) (state : Ty) (ret : Option Ty) (what : String) : M Unit := do
  if params.isEmpty || params.length > 2 then
    err body.sp s!"a {what} takes one state, or two for a step"
  let caps ← captures body
  let mut inner : Body := { ctx := .fn }
  for .mk n pt _ in params do
    let t ← ty pt
    expectTy t state pt.sp
    inner := { inner with scopes := [(n.text, t, .none) :: inner.scopes.head!] }
  for (n, t) in caps do inner := { inner with scopes := [(n, t) :: inner.scopes.head!] }
  withBody inner do let _ ← expr body ret

/-- `lift_action`: a closure taking a step, as an action. -/
def liftAction (params : List Param) (body : Expr) (state : Ty) : M Unit := do
  let [.mk n pt _] := params | err body.sp "a fairness's action takes one state"
  let caps ← captures body
  let t ← ty pt
  expectTy t state pt.sp
  let mut inner : Body := { ctx := .action, scopes := [[(n.text, t, .none)]] }
  for (cn, ct) in caps do inner := { inner with scopes := [(cn, ct) :: inner.scopes.head!] }
  withBody inner (stepBranch body state)

set_option linter.unusedVariables false in
mutual

/-- `fairness_in`. -/
def fairnessInAt (fuel : Nat) (e : Expr) (state : Ty) (depth : Nat) : M Unit := do
  let fuel + 1 := fuel | err e.sp "check: formula nests deeper than checkDepth"
  let fairnessIn := fairnessInAt fuel; let temporal := temporalAt fuel; let fair := fairAt fuel
  if depth > 32 then err e.sp "this fairness refers to itself"
  match e.k with
  | .seq items => for i in items do fairnessIn i state depth
  | .quant .all bs (.mk stmts tail bsp) =>
    unless stmts.isEmpty do bad bsp "a fairness's quantifier has no `let`s"
    let _ ← names bs "a fairness's"
    fairnessIn tail state depth
  | .path p =>
    let key ← qualify p
    noteRes p.span (.fn key)
    match (← get).callables.get? key with
    | some (.formula item true u) => inUnit u (fairnessIn (blockTail item.body) state (depth + 1))
    | _ => err e.sp s!"{pathText p} isn't a function to `Fairness`"
  | .call (.mk (.path p) _) args =>
    match pathText p with
    | "weakly_fair" | "strongly_fair" =>
      let mut actionArg : Option Expr := none
      let mut changesArg : Option Expr := none
      for .mk n v in args do
        match n.map (·.text) with
        | none => if actionArg.isNone then actionArg := some v else
            err v.sp "a fairness takes an action and, optionally, `changes: |s: State| ..`"
        | some "changes" => if changesArg.isNone then changesArg := some v else
            err v.sp "a fairness takes an action and, optionally, `changes: |s: State| ..`"
        | _ => err v.sp "a fairness takes an action and, optionally, `changes: |s: State| ..`"
      let some a := actionArg | err e.sp "a fairness takes an action"
      match a.k with
      | .path ap =>
        let key ← qualify ap
        noteRes ap.span (.fn key)
        match (← get).callables.get? key with
        | some (.action ps _) => if ps == [state] then pure () else
            err a.sp s!"{pathText ap} isn't an action of `self` alone"
        | _ => err a.sp s!"{pathText ap} isn't an action of `self` alone"
      | .closure ps body => liftAction ps body state
      | _ => err a.sp "a fairness takes an action: `State::next` or `|s: State| s.step(p)`"
      if let some c := changesArg then
        let .closure ps body := c.k | err c.sp "changes takes a closure: `|s: State| (s.x, s.y)`"
        if ps.length != 1 then err c.sp "changes takes one state"
        withBody (freshBody .formula) (liftFn ps body state none "view")
    | _ => match (← get).callables.get? (← qualify p) with
      | some (.formula item true u) =>
        if args.isEmpty then inUnit u (fairnessIn (blockTail item.body) state (depth + 1))
        else err e.sp "a fairness is weakly_fair(..) or strongly_fair(..)"
      | _ => err e.sp "a fairness is weakly_fair(..) or strongly_fair(..)"
  | .call .. => err e.sp "not a fairness"
  | _ => err e.sp "a fairness is weakly_fair(..), strongly_fair(..), or `all` of them"

/-- `temporal_expr`: a temporal formula; `around` says whether an operator encloses it, and
`changes` is the nearest enclosing `within(k)`. -/
def temporalAt (fuel : Nat) (e : Expr) (state : Ty) (depth : Nat) (around : Bool) (changes : Option Nat) : M T := do
  let fuel + 1 := fuel | err e.sp "check: formula nests deeper than checkDepth"
  let fairnessIn := fairnessInAt fuel; let temporal := temporalAt fuel; let fair := fairAt fuel
  if depth > 32 then err e.sp "this formula refers to itself"
  match e.k with
  | .within k (.mk stmts tail bsp) =>
    unless stmts.isEmpty do bad bsp "within(k) encloses a formula, not statements"
    let p ← temporal tail state depth around (some k)
    stateFormula p tail.sp
    return .branch
  | .call callee args =>
    let .path p := callee.k | err e.sp "not a temporal formula"
    let name := pathText p
    positional args
    let arg (i : Nat) : M T := temporal (args[i]!.value) state depth true changes
    let isFormula0 := args.isEmpty && (match (← get).callables.get? (← qualify p) with
      | some (.formula ..) => true | _ => false)
    if ["almost_surely", "positively_all", "positively_exists"].contains name && !isFormula0 then
      if changes.isSome then err e.sp "within(k) does not bound probability properties"
      let [.mk _ a] := args | err e.sp "a probability property takes one `eventually(P)` argument"
      let goal ← match a.k with
        | .call (.mk (.path ep) _) eargs =>
          if ep.segments.length == 1 && pathText ep == "eventually" then
            match eargs with
            | [.mk none v] => pure v
            | _ => err a.sp "eventually(P) takes one state predicate"
          else err a.sp "a probability property needs `eventually(P)`"
        | _ => err a.sp "a probability property needs `eventually(P)`"
      match ← temporal goal state depth true none with
      | .state true => return .prob
      | _ => err goal.sp "probability reachability needs a closed predicate of one state"
    if let some since := historyOp name then
      if changes.isSome then err e.sp s!"bounded past operator {name} is not supported yet"
      if since then
        if args.length != 2 then err e.sp "since takes two history predicates"
      else if args.length != 1 then err e.sp s!"{name} takes one history predicate"
      for i in List.range args.length do
        historyPredicate (← arg i) args[i]!.value.sp
      return .past
    if ← branchingOp name changes e.sp then
      if args.length != 1 then err e.sp s!"{name} takes one formula"
      stateFormula (← arg 0) args[0]!.value.sp
      return .branch
    match name, args.length with
    | "always", 1 => match ← arg 0 with
      | .branch => return .branch
      | p => return .always p
    | "eventually", 1 =>
      let p ← arg 0
      if changes.isSome || p.isBranch then
        err e.sp "eventually is linear-time; use inevitably for all progressing paths, or possibly for some path"
      return .eventually p
    | "leads_to", 2 =>
      let p ← arg 0
      let q ← arg 1
      if changes.isSome then
        stateFormula p args[0]!.value.sp
        stateFormula q args[1]!.value.sp
        return .branch
      if p.isBranch || q.isBranch then err e.sp "leads_to takes linear-time formulas outside within(k)"
      return .leadsTo p q
    | "always", _ | "eventually", _ => err e.sp s!"{name} takes one formula"
    | "leads_to", _ => err e.sp "leads_to takes two formulas"
    | "weakly_fair", _ | "strongly_fair", _ => fair e state depth
    | _, _ => match (← get).callables.get? (← qualify p) with
      | some (.formula item false u) =>
        if args.isEmpty then inUnit u (temporal (blockTail item.body) state (depth + 1) around changes)
        else err e.sp s!"{name} isn't a temporal formula"
      | some (.formula item true u) =>
        if args.isEmpty then inUnit u (fair (blockTail item.body) state (depth + 1))
        else err e.sp s!"{name} isn't a temporal formula"
      | _ => err e.sp s!"{name} isn't a temporal formula"
  | .unary .not x => match ← temporal x state depth around changes with
    | .branch => return .branch
    | .past => return .past
    | p => return .not p
  | .binary op lhs rhs =>
    if !(op == .and || op == .or || op == .implies) then
      err e.sp "a temporal formula is always, eventually, leads_to, weakly_fair, strongly_fair, a predicate, or these combined"
    let l ← temporal lhs state depth around changes
    let r ← temporal rhs state depth around changes
    if l.isBranch || r.isBranch then
      stateFormula l lhs.sp; stateFormula r rhs.sp
      return .branch
    if l.isPast || r.isPast then
      historyPredicate l lhs.sp; historyPredicate r rhs.sp
      return .past
    return match op with
      | .and => .and [l, r]
      | .or => .or [l, r]
      | _ => .implies l r
  | .quant qu bs (.mk stmts tail bsp) =>
    if !(qu == .all || qu == .exists_) then
      err e.sp "a temporal formula is always, eventually, leads_to, weakly_fair, strongly_fair, a predicate, or these combined"
    unless stmts.isEmpty do bad bsp "a formula's quantifier has no `let`s"
    scope do
      let _ ← names bs "a formula's"
      let inner ← temporal tail state depth around changes
      if inner.isBranch then
        err e.sp "a domain quantifier over branching-time formulas isn't supported; quantify inside a state predicate instead"
      return if qu == .all then .all inner else .any inner
  | .any (_ :: _) _ => err e.sp "`any` chooses steps, in an action; for a Boolean quantifier write `exists x: T { .. }`"
  | .block (.mk [] tail _) => temporal tail state depth around changes
  | .closure ps body =>
    if ps.length == 2 && !around then
      err e.sp "a step predicate in a temporal formula needs `always` or `eventually` around it, as TLA+'s `[][A]_v` and `<><<A>>_v`"
    let caps ← captures body
    liftFn ps body state (some .bool) "predicate"
    return if ps.length == 1 then .state caps.isEmpty else .step
  | .path p => match (← get).callables.get? (← qualify p) with
    | some (.fn params ret) =>
      if ret == .bool && params.all (· == state) then
        match params.length with
        | 1 => return .state true
        | 2 =>
          if !around then
            err e.sp "a step predicate in a temporal formula needs `always` or `eventually` around it, as TLA+'s `[][A]_v` and `<><<A>>_v`"
          return .step
        | _ => err e.sp s!"{pathText p} isn't a predicate of a state or a step"
      else err e.sp s!"{pathText p} isn't a predicate or a formula"
    | some (.formula item false u) => inUnit u (temporal (blockTail item.body) state (depth + 1) around changes)
    | some (.formula item true u) => inUnit u (fair (blockTail item.body) state (depth + 1))
    | _ => err e.sp s!"{pathText p} isn't a predicate or a formula"
  | _ => err e.sp "a temporal formula is always, eventually, leads_to, weakly_fair, strongly_fair, a predicate, or these combined"

/-- `fair`: a fairness in a temporal formula. -/
def fairAt (fuel : Nat) (e : Expr) (state : Ty) (depth : Nat) : M T := do
  let fuel + 1 := fuel | err e.sp "check: formula nests deeper than checkDepth"
  let fairnessIn := fairnessInAt fuel; let temporal := temporalAt fuel; let fair := fairAt fuel
  fairnessIn e state depth
  return .fair

end

def fairnessIn (e : Expr) (state : Ty) (depth : Nat) : M Unit := fairnessInAt checkDepth e state depth
def temporal (e : Expr) (state : Ty) (depth : Nat) (around : Bool) (changes : Option Nat) : M T := temporalAt checkDepth e state depth around changes
def fair (e : Expr) (state : Ty) (depth : Nat) : M T := fairAt checkDepth e state depth

/-! ## The model -/

/-- The settings of a model, in `lower.rs`'s order. `rankings` (F0017) is accepted and not
checked here: only `spock prove` reads it. -/
def settingKeys : List String :=
  ["init", "next", "assumptions", "invariants", "inductive", "step_properties", "constraints",
   "step_constraints", "properties", "fairness", "rankings", "symmetry", "view", "deadlock", "terminal",
   "hidden", "inputs", "environment", "log", "expect"]

def listOf (e : Expr) : List Expr := match e.k with
  | .seq items => items
  | _ => [e]

def callable (e : Expr) (what : String) : M (String × Callable) := do
  if let .genericPath p targs (some m) := e.k then
    let base ← qualify p
    if (← get).genericStructs.contains base then
      if let .def_ id ← instGeneric base targs e.sp then
        ensureMono id
        let name := (← defOf id).name
        let key := s!"{name}::{m.text}"
        noteRes p.span (.fn key)
        match (← get).callables.get? key with
        | some c => return (key, c)
        | none => err m.span s!"there's no function {name}::{m.text}"
  let .path p := e.k | err e.sp s!"{what} names a function: `State::{what}`"
  let key ← qualify p
  noteRes p.span (.fn key)
  match (← get).callables.get? key with
  | some c => return (key, c)
  | none => err p.span s!"there's no function {pathText p}"

def findSpec (p : Path) : M (SpecItem × Nat) := do
  match (← get).specs.get? (← qualify p) with
  | some f => return f
  | none => err p.span s!"there's no spec {pathText p}"

def specSettings (sp : SpecItem) (u : Nat) : M (List (String × Expr)) := do
  let file := some (← get).units[u]!.path
  let mut out : List (String × Expr) := []
  for e in sp.entries do
    let .set k v _ := e | continue
    if !["init", "next", "fairness"].contains k.text then
      throw { file, span := k.span, msg := s!"a spec has init, next and fairness; {k.text} is a model's" }
    if (out.lookup k.text).isSome then throw { file, span := k.span, msg := s!"{k.text} is set twice" }
    out := out ++ [(k.text, v)]
  return out

/-- `behavior`: the init and next actions settings give, and the state type. -/
def behavior (settings : List (String × Expr)) (owner : String) (name : Ident) : M (String × String × Ty) := do
  let some init := settings.lookup "init" | err name.span s!"{owner} {name.text} needs `init = State::init;`"
  let (ik, .action ips ret) ← callable init "init" | err init.sp "init is an action"
  unless ips.isEmpty do bad init.sp s!"{ik} takes parameters, and init can't"
  let some next := settings.lookup "next" | err name.span s!"{owner} {name.text} needs `next = State::next;`"
  let (nk, .action nps nret) ← callable next "next" | err next.sp "next is an action"
  if nps != [ret] || nret != ret then
    err next.sp s!"{nk} must take only `self` and return the state init returns"
  return (ik, nk, ret)

/-- The actions `next` takes steps of, directly or through other actions. -/
def reached (next : String) : M (List String) := do
  let stepped := (← get).stepped
  -- Each round pops one action; an action is pushed once, when first seen.
  let rec go : Nat → List String → List String → List String
    | 0, _, seen | _, [], seen => seen
    | n + 1, a :: rest, seen =>
      let (seen, todo) := (stepped.getD a []).foldl (fun (seen, todo) c =>
        if !seen.contains c then (c :: seen, c :: todo) else (seen, todo)) (seen, rest)
      go n todo seen
  return go (stepped.fold (fun k _ cs => k + cs.length) 1) [next] []

/-- `actions_of`: the actions `hidden`, `inputs` or `environment` lists. -/
def actionsOf (value : Expr) (key init next : String) (state : Ty) : M (List String) := do
  let r ← reached next
  let mut ids : List String := []
  for e in listOf value do
    let .path _ := e.k | err e.sp s!"{key} lists actions: `{key} = [State::lose]`"
    let (name, c) ← callable e key
    let .action ps ret := c | err e.sp s!"{name} isn't an action, and {key} lists actions"
    if name == init then err e.sp s!"{name} makes initial states, so it is no step for {key}"
    if name == next then err e.sp s!"{name} is next; {key} lists actions next takes steps of"
    if ps.head? != some state || ret != state then
      err e.sp s!"{name} must take `self` and return the state, as {key} lists steps"
    if !r.contains name then err e.sp s!"next never takes a step of {name}, so listing it in {key} says nothing"
    if ids.contains name then err e.sp s!"{key} lists {name} twice"
    ids := ids ++ [name]
  return ids

/-- Resolved F0026 references for one concrete model, separate from search properties. -/
structure Contract where
  subject : String
  admission : String
  promise : String

private def contractFn (e : Expr) : M (String × List Ty × Ty) := do
  let (key, c) ← callable e "contracts"
  let .fn args result := c | err e.sp s!"{key} must be a pure function"
  return (key, args, result)

private def contractPredicate (e : Expr) (role : String) (expected : List Ty) : M String := do
  let (key, args, result) ← contractFn e
  if args != expected || result != .bool then
    let names ← expected.mapM showTy
    err e.sp s!"contract {role} must be fn({", ".intercalate names}) -> Bool"
  return key

private def resolveContracts (e : Expr) : M (List Contract) := do
  let msg := "contracts requires a nonempty list of triples"
  let .seq items := e.k | err e.sp msg
  if items.isEmpty then err e.sp msg
  let mut requests : List Contract := []
  for item in items do
    let .tuple [f, p, q] := item.k
      | err item.sp "expected a contract triple (subject, admission, promise)"
    let (subject, args, result) ← contractFn f
    if requests.any (·.subject == subject) then err f.sp "duplicate contract for this function"
    if args != [.bv false 8] then err f.sp "contracts require one u8 input"
    let admission ← contractPredicate p "admission" args
    let promise ← contractPredicate q "promise" (args ++ [result])
    requests := { subject, admission, promise } :: requests
  return requests.reverse

/-- What `expect` can name, plus the separate contract requests. -/
structure ModelInfo where
  contracts : List Contract := []
  deadlock : Bool := true
  assumptions : List String := []
  invariants : List String := []
  inductive_ : List String := []
  stepProperties : List String := []
  properties : List String := []

def expectSetting (value : Expr) (m : ModelInfo) (assumptionsOnly : Bool) : M String := do
  let help := "expect is `ok`, `empty_init`, `deadlock`, `assumption`, `invariant`, `step_property` or `property`"
  let (kind, arg) ← match value.k with
    | .path p => if p.segments.length == 1 then pure (pathText p, none) else err value.sp help
    | .call (.mk (.path p) _) args =>
      if p.segments.length != 1 then err value.sp help
      let kind := pathText p
      if kind == "ok" || kind == "empty_init" || kind == "deadlock" then err value.sp s!"`{kind}` takes no name"
      if !["assumption", "invariant", "step_property", "property"].contains kind then err value.sp help
      let [.mk none a] := args | err value.sp s!"`{kind}(name)` names one item of the model"
      let .path target := a.k | err a.sp s!"`{kind}(..)` takes a name, such as `State::safe`"
      pure (kind, some target)
    | _ => err value.sp help
  let has (xs : List String) (t : Path) : M Bool := do return xs.contains (← qualify t)
  match kind, arg with
  | "ok", none => return "ok"
  | "empty_init", none =>
    if assumptionsOnly then err value.sp "`empty_init` requires a stateful model"
    return "empty_init"
  | "deadlock", none =>
    if !m.deadlock then err value.sp "the model has `deadlock = false`, so it can't deadlock"
    return "deadlock"
  | "assumption", none =>
    if m.assumptions.isEmpty then err value.sp "the model has no assumptions"
    return "assumption"
  | "assumption", some t =>
    unless ← has m.assumptions t do bad t.span s!"{pathText t} isn't one of the model's assumptions"
    return "assumption"
  | "invariant", none => return "invariant"
  | "invariant", some t =>
    unless (← has m.invariants t) || (← has m.inductive_ t) do
      bad t.span s!"{pathText t} isn't one of the model's invariants"
    return "invariant"
  | "step_property", none =>
    if m.stepProperties.isEmpty then err value.sp "the model has no step properties"
    return "step_property"
  | "step_property", some t =>
    unless ← has m.stepProperties t do bad t.span s!"{pathText t} isn't one of the model's step properties"
    return "step_property"
  | "property", none =>
    if m.properties.isEmpty then err value.sp "the model has no properties"
    return "property"
  | "property", some t =>
    let qt ← qualify t
    unless m.properties.any (fun n => n == pathText t || n == qt) do
      bad t.span s!"{pathText t} isn't one of the model's properties"
    return "property"
  | _, _ => err value.sp help

/-- `refinement`: `refines Spec via map`. Returns the properties and step property it adds. -/
def refinement (r : Refinement) (state : Ty) : M (List String × String) := do
  let (sp, u) ← findSpec r.spec
  let settings ← specSettings sp u
  let (ik, nk, high) ← inUnit u (behavior settings "spec" sp.name)
  if (← get).record then
    let mk ← qualify r.map
    let rec_ : RefineRec := { settings, unit := u, state := high, init := ik, next := nk, map := mk }
    modify fun s => { s with refined := s.refined.push rec_ }
  let nf ← inUnit u do
    let fs := (settings.lookup "fairness").map listOf |>.getD []
    let mut n := 0
    for e in fs do
      withBody (freshBody .formula) (fairnessIn e high 0)
      n := n + 1
    return n
  match (← get).callables.get? (← qualify r.map) with
  | some (.fn ps ret) =>
    unless ps == [state] && ret == high do
      bad r.map.span s!"{pathText r.map} must be fn(self) -> {← showQ high} to map the model's states to {pathText r.spec}'s"
  | _ => err r.map.span s!"{pathText r.map} must be fn(self) -> {← showQ high} to map the model's states to {pathText r.spec}'s"
  let name := s!"refines {pathText r.spec} via {pathText r.map}"
  let fair := (List.range nf).map fun k => if nf == 1 then s!"{name}: fairness" else s!"{name}: fairness {k + 1}"
  return ([s!"{name}: initial states"] ++ fair, name)

/-- `no_states`: a model of assumptions alone. -/
def noStates (settings : List (String × Expr)) (refinements : List Refinement) : M (String × String × Ty) := do
  let m := (← get).model.name
  for key in settingKeys.filter (fun k => k != "assumptions" && k != "expect") do
    if let some e := settings.lookup key then
      err e.sp s!"model {m.text} has no states without init and next, so its {key} would check nothing"
  if let some r := refinements.head? then
    err r.span s!"model {m.text} has no states without init and next, so refines would check nothing"
  let state ← match (← get).names.get? "State" with
    | some (.def_ id) => match (← defOf id).kind with
      | .struct _ => pure id
      | _ => pushType ⟨"State", .struct []⟩
    | _ => pushType ⟨"State", .struct []⟩
  return ("init (no states)", "next (no states)", .def_ state)

/-- `lower_model`. -/
def lowerModel (experimental : Bool) : M ModelInfo := do
  let mut info : ModelInfo := {}
  let model := (← get).model
  let mut settings : List (String × Expr) := []
  let mut spec : Option Path := none
  let mut refinements : List Refinement := []
  for e in model.entries do
    match e with
    | .set k v _ =>
      if k.text == "contracts" then
        unless experimental do err k.span "`contracts` requires --contract-feasibility"
        info := { info with contracts := ← resolveContracts v }
        continue
      if !settingKeys.contains k.text then
        err k.span s!"a model has no setting {k.text}; it has {", ".intercalate settingKeys}, spec and refines"
      if (settings.lookup k.text).isSome then err k.span s!"{k.text} is set twice"
      settings := settings ++ [(k.text, v)]
    | .spec p sp =>
      if spec.isSome then err sp "spec is set twice"
      spec := some p
    | .refines rs sp =>
      if !refinements.isEmpty then err sp "refines is set twice"
      refinements := rs
    | _ => pure ()
  let behaviorOf : Option (List (String × Expr) × Nat × SpecItem) ← match spec with
    | some p => do
      for key in ["init", "next", "fairness"] do
        if let some e := settings.lookup key then
          err e.sp s!"the model's spec, {pathText p}, gives its {key}"
      let (sp, u) ← findSpec p
      pure (some (← specSettings sp u, u, sp))
    | none => pure none
  let assumes := ((settings.lookup "assumptions").map (fun e => !(listOf e).isEmpty)).getD false
  let noSt := spec.isNone && assumes && (settings.lookup "init").isNone && (settings.lookup "next").isNone
  let (init, next, ret) ← match behaviorOf with
    | some (ss, u, sp) => inUnit u (behavior ss "spec" sp.name)
    | none => if noSt then noStates settings refinements else behavior settings "model" model.name
  modify fun s => { s with stateTy := some ret }
  let mut hidden : List String := []
  if let some v := settings.lookup "hidden" then hidden ← actionsOf v "hidden" init next ret
  let mut hasInputs := false
  if let some v := settings.lookup "inputs" then
    let inputs ← actionsOf v "inputs" init next ret
    if let some a := inputs.find? hidden.contains then
      err v.sp s!"{a} is hidden, and inputs lists what a test gives and sees"
    hasInputs := true
  if let some v := settings.lookup "environment" then
    if !hasInputs then
      err v.sp "environment says whose hidden steps are the environment's, and needs inputs: `inputs = [State::submit]`"
    let env ← actionsOf v "environment" init next ret
    if let some a := env.find? (!hidden.contains ·) then
      err v.sp s!"{a} isn't hidden, and environment lists hidden actions; a test gives the environment's other steps, so list them in inputs"
  if let some v := settings.lookup "log" then
    let shape := "log names an action that maps a line to a step: `log = State::from_log`, with `action from_log(self, line: Line) -> State`"
    let .path _ := v.k | err v.sp shape
    let (name, c) ← callable v "log"
    let .action ps r := c | err v.sp s!"{name} isn't an action; {shape}"
    if name == init || name == next then
      err v.sp s!"{name} is the model's {if name == init then "init" else "next"}; {shape}"
    if ps.length != 2 || ps.head? != some ret || r != ret then
      err v.sp s!"{name} must take `self` and one line, and return the state; {shape}"
  if let some v := settings.lookup "assumptions" then
    for e in listOf v do
      let (name, c) ← callable e "assumptions"
      match c with
      | .fn [] .bool => info := { info with assumptions := info.assumptions ++ [name] }
      | _ => err e.sp s!"{name} must be fn() -> Bool to be one of the assumptions"
  let predicates (key : String) (states : Nat) : M (List String) := do
    let some v := settings.lookup key | return []
    let mut ids : List String := []
    for e in listOf v do
      let (name, c) ← callable e key
      match c with
      | .fn ps _ =>
        if ps.length == states && ps.all (· == ret) then ids := ids ++ [name]
        else err e.sp s!"{name} must be {if states == 1 then "fn(self) -> Bool" else "fn(self, next: State) -> Bool"} to be one of the {key}"
      | _ => err e.sp s!"{name} must be {if states == 1 then "fn(self) -> Bool" else "fn(self, next: State) -> Bool"} to be one of the {key}"
    return ids
  info := { info with invariants := ← predicates "invariants" 1, inductive_ := ← predicates "inductive" 1 }
  let _ ← predicates "constraints" 1
  info := { info with stepProperties := ← predicates "step_properties" 2 }
  let _ ← predicates "step_constraints" 2
  if let some v := settings.lookup "view" then
    let (name, c) ← callable v "view"
    match c with
    | .fn ps _ => unless ps == [ret] do bad v.sp s!"{name} must be fn(self) -> T to be the view"
    | _ => err v.sp s!"{name} must be fn(self) -> T to be the view"
  if let some v := settings.lookup "symmetry" then
    for e in listOf v do
      let .path p := e.k | err e.sp "symmetry lists abstract types"
      match (← get).names.get? (← qualify p) with
      | some (.def_ id) => match (← defOf id).kind with
        | .atoms _ => pure ()
        | _ => err e.sp s!"{pathText p} isn't an abstract type"
      | _ => err e.sp s!"{pathText p} isn't an abstract type"
  if let some v := settings.lookup "deadlock" then
    let .bool b := v.k | err v.sp "deadlock is `true` or `false`"
    info := { info with deadlock := b }
  if let some v := settings.lookup "terminal" then
    if !info.deadlock then err v.sp "the model has `deadlock = false`, so `terminal` does nothing"
    let (name, c) ← callable v "terminal"
    match c with
    | .fn ps .bool => unless ps == [ret] do bad v.sp s!"{name} must be fn(self) -> Bool to be terminal"
    | _ => err v.sp s!"{name} must be fn(self) -> Bool to be terminal"
  if let some v := settings.lookup "properties" then
    for e in listOf v do
      let (name, formula) ← withBody (freshBody .formula) do
        match e.k with
        | .path p => match (← get).callables.get? (← qualify p) with
          | some (.formula item fairness u) =>
            let f ← inUnit u (if fairness then fair (blockTail item.body) ret 0
              else temporal (blockTail item.body) ret 0 false none)
            pure (pathText p, f)
          | some (.fn ..) => err e.sp s!"{pathText p} is a predicate; a property is a fn to `Temporal` or `Fairness`"
          | _ => err e.sp s!"{pathText p} isn't a function to `Temporal` or `Fairness`"
        | _ => pure (s!"property {info.properties.length + 1}", ← temporal e ret 0 false none)
      if formula.subformulas.tail.any (fun | .prob => true | _ => false) then
        err e.sp "a probability assertion must be the whole property"
      match formula with
      | .branch | .always .past => pure ()
      | _ =>
        if formula.subformulas.any T.isPast then
          err e.sp "past-time predicates need a whole property of the form always(history)"
      info := { info with properties := info.properties ++ [name] }
  match behaviorOf with
  | some (ss, u, _) => inUnit u do
      for e in ((ss.lookup "fairness").map listOf).getD [] do
        withBody (freshBody .formula) (fairnessIn e ret 0)
  | none =>
    for e in ((settings.lookup "fairness").map listOf).getD [] do
      withBody (freshBody .formula) (fairnessIn e ret 0)
  for r in refinements do
    let (props, steps) ← refinement r ret
    info := { info with properties := info.properties ++ props, stepProperties := info.stepProperties ++ [steps] }
  if let some v := settings.lookup "expect" then
    let x ← expectSetting v info noSt
    modify fun s => { s with expect := x }
  return info

/-- `mark_recursion`: no action reaches itself through the actions it steps or asks `enabled`
about, directly or through functions. -/
def markRecursion : M Unit := do
  let s ← get
  for (a, c) in s.callables.toList do
    let .action .. := c | continue
    let mut seen : List String := []
    let mut todo := s.refs.getD a []
    let mut loopDone := false
    for _ in [0:checkDepth] do
      match todo with
      | [] => do loopDone := true; break
      | n :: rest =>
        todo := rest
        if n == a then
          err default s!"action {a} reaches itself, through the actions it takes steps of or asks `enabled` about; an action can't be recursive"
        if !seen.contains n then
          seen := n :: seen
          todo := s.refs.getD n [] ++ todo
    unless loopDone do throw { span := default, msg := "check: a loop ran past checkDepth rounds" }

/-- `Lowerer::run`, after `resolve_model` and the units. -/
def run (experimental : Bool) : M ModelInfo := do
  declareTypes
  declareConsts experimental
  checkGivens
  defineTypes
  declareCallables
  declareDerived
  declareSpecs
  let errors := (← defineConsts) ++ (← defineCallables)
  if let some d ← firstError errors then throw d
  let info ← inUnit 0 (lowerModel experimental)
  if let some d ← firstError (← drainPending) then throw d
  markRecursion
  return info

/-- F0026 needs the declaration checks from effects::check_decl and
Effects::conforms even for operations the counter never calls. Inspect the
lifted file, where the interface still exists and its Self names the trait. -/
private def checkContractHandler (file : File) (decl : InterfaceItem) (handler : Ident) :
    Except Diag Unit := do
  let iface := decl.name.text
  let h := handler.text
  unless file.items.any (fun | .struct s => s.name.text == h | _ => false) do
    throw { span := handler.span, msg := s!"the handler of {iface} must be a struct" }
  let methods := file.items.flatMap fun
    | .impl i => if i.ty.text == h then i.items else []
    | _ => []
  let want := fun t => Pure.tyText (Effects.ty { map := [(iface, h)] } t)
  let actual := fun t => Pure.tyText (Effects.selfTo h t)
  let isIface := fun t => Pure.tyText t == iface
  let mut seen := []
  for op in decl.ops do
    let name := op.name.text
    if seen.contains name then
      throw { span := op.name.span, msg := s!"{iface} has two operations {name}" }
    seen := name :: seen
    if op.read then
      if (Pure.walkTy checkDepth #[] op.ret).any isIface then
        throw { span := op.span, msg := s!"a read of {iface} gives a value" }
    else
      let pair := match op.ret with
        | .mk (.tuple [first, _]) _ => op.selfParam.isSome && isIface first
        | _ => false
      unless op.kind == .action && !op.spec && (isIface op.ret || pair) do
        throw { span := op.span, msg := s!"an operation returns {iface}, or {iface} and a result" }
    let some f := methods.find? (·.name.text == name)
      | throw { span := handler.span,
                msg := s!"{h} has no {if op.read then "function" else "action"} {name} of {iface}" }
    let params := op.params.map (want ∘ Pure.paramTy)
    unless f.kind == op.kind && f.isSpec == op.spec &&
        f.selfParam.isSome == op.selfParam.isSome &&
        (!op.read || f.selfParam.any (·.mode == .borrow)) &&
        f.params.map (actual ∘ Pure.paramTy) == params && actual f.ret == want op.ret do
      throw { span := f.name.span, msg := s!"{h}::{name} must be declared with the signature from {iface}" }

/-- Whether `lower.rs` accepts `model` of the graph's entry, every constant bound: `ok`, or the
first error `check` finds. -/
def checkModelInfo (g : Graph) (model : String) (record experimental : Bool)
    (staticOnly : Bool := false) (structLets : Bool := false) : Except Diag (ModelInfo × St) := do
  let some entry := g.files.head? | throw { span := default, msg := "no entry file" }
  let diag := fun (d : Effects.Diag) => ({ file := d.file, span := d.span, msg := d.msg } : Diag)
  -- The dump is the parser's tree: pure traits are read away here, and effect traits lifted
  -- inside `resolve`, as `effects::resolve` does.
  let ast ← (Pure.read entry.ast).mapError diag
  -- Contracts materializes m[I=H,...] as a child carrying the effect pins.
  -- Only split a selector when there is no such model in the tree.
  let (model, named) : String × Effects.Subst := match model.splitOn "[" with
    | [base, tail] =>
      if (Effects.models ast).any (·.name.text == model) then (model, [])
      else (base, ((tail.dropEnd 1).toString.splitOn ", ").filterMap fun (pair : String) =>
        match pair.splitOn "=" with
        | [i, h] => some (i, h)
        | _ => none)
    | _ => (model, [])
  let bound ← (Effects.resolve ast (some model)).mapError diag
  let (resolved, plain) ← (Effects.resolvePlain bound model named).mapError diag
  let rm ← resolveModel resolved model
  let units ← mkUnits resolved g
  let (info, st) ← (run experimental).run { units, model := rm, record, plain, staticOnly, structLets }
  if !record && !experimental then return (info, st)
  -- The bound interfaces, for the effect form: `resolve` has replaced them by their handlers.
  -- Their operations: a read (`&self`) or `spec fn` leaves the handler as it is.
  let lifted := (Effects.lift ast).getD ast
  let ifaces := lifted.items.filterMap fun | .interface i => some i | _ => none
  let handlers := (Effects.bindings lifted (some model)).filterMap fun (i, h) =>
    (ifaces.find? (·.name.text == i.text)).map (·, h)
  if experimental then
    for (decl, h) in handlers do checkContractHandler lifted decl h
  let effects := handlers.map fun (d, h) => (d.name.text, h.text,
    (d.ops.filter fun o => !o.read && !o.spec).map (·.name.text))
  return (info, { st with effects })

/-- Ordinary consumers cannot silently accept a contract request. -/
def checkModel (g : Graph) (model : String) (record : Bool := false) : Except Diag St :=
  (checkModelInfo g model record false).map Prod.snd

/-- The static differential may classify types with no proof layout. -/
def checkStatic (g : Graph) (model : String) (record : Bool := false) : Except Diag St :=
  (checkModelInfo g model record false (staticOnly := true)).map Prod.snd

/-- Every recorded expression's file, span and type, shown as `lower.rs` shows types. -/
def typedText (st : St) : Array (String × Nat × Nat × String) :=
  st.typed.map fun (f, sp, t) =>
    match (showTy t).run st with
    | .ok (s, _) => (f, sp.lo, sp.hi, s)
    | .error _ => (f, sp.lo, sp.hi, "?")

end Surface.Check
