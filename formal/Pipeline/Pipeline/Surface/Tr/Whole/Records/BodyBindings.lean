import Pipeline.Surface.Tr.Pattern
import Pipeline.Surface.Tr.Whole.Records.CheckerLemmas

/-! F0019, #440. Binding provenance is an ordered list of checker writes.
A source identifier may also be the spelling of an internal slot. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyBindings
open _root_.Surface
open _root_.Surface.Check (M St Opaque)
open BodyHistory

structure Write where
  origin : BindingOrigin
  ty : Check.Ty
  info : Opaque := .none

def push (s : St) (w : Write) : St :=
  let localVar := (w.origin.name,w.ty,w.info)
  { s with body := { s.body with scopes := match s.body.scopes with
    | sc :: rest => (localVar :: sc) :: rest
    | [] => [[localVar]] } }

def visible (s : St) (name : String) :=
  s.body.scopes.findSome? fun sc => sc.lookup name

theorem visiblePush (s : St) (w : Write) (name : String) :
    visible (push s w) name =
      if name = w.origin.name then some (w.ty,w.info) else visible s name := by
  unfold visible push
  by_cases eq : name = w.origin.name
  · cases s.body.scopes <;> simp [eq]
  · have no := beq_eq_false_iff_ne.mpr eq
    cases s.body.scopes <;> simp only [List.findSome?_cons,List.lookup_cons,no,ite_eq_right eq] <;> rfl

/-- A slot and a source name compete by introduction order, irrespective
of the spelling. Every surviving local comes from the last such write
or the enclosing scope. -/
theorem latest (ws : List Write) (s : St) (name : String) :
    visible (ws.foldl push s) name =
      match ws.reverse.find? (fun w => w.origin.name == name) with
      | some w => some (w.ty,w.info)
      | none => visible s name := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.find?_append]
    cases ws.reverse.find? (fun w => w.origin.name == name) with
    | some _ => rfl
    | none =>
      rw [visiblePush]
      by_cases eq : name = w.origin.name <;> simp [eq,Ne.symm]

/-- The index is the checker depth. In particular a tuple first binds
its own slot, then every component in order, using the corresponding
opaque component even for a nested tuple. -/
def writes : Nat → Pattern → Check.Ty → Opaque → List Write
  | _+1,.mk (.path path) _,t,o => [⟨.source (Check.pathText path),t,o⟩]
  | _+1,.mk .wild _,t,_ => [⟨.source "_",t,.none⟩]
  | d+1,.mk (.tuple ps) _,.tuple ts,o =>
    ⟨.tuple,.tuple ts,.none⟩ :: (ps.zip ts).zipIdx.flatMap fun ((p,t),i) =>
      writes d p t (o.component i)
  | _,_,_,_ => []

/-- A structural projection common to both depth budgets. The checker's
depth and the translator's remaining fuel need not coincide. -/
def origins : Pattern → List BindingOrigin
  | .mk (.path q) _ => [.source (Check.pathText q)]
  | .mk .wild _ => [.source "_"]
  | .mk (.tuple ps) _ => .tuple :: ps.flatMap origins
  | .mk (.named _ fields _) _ => fields.flatMap fun field =>
    match _h : field.2 with
    | some sub => origins sub
    | none => [.source field.1.text]
  | _ => []
termination_by p => sizeOf p
decreasing_by
  all_goals
    first | decreasing_tactic
          | have lt := List.sizeOf_lt_of_mem (show field ∈ fields by assumption)
            obtain ⟨x,q⟩ := field
            change q = some sub at _h
            subst q
            simp_wf
            simp only [Prod.mk.sizeOf_spec,Option.some.sizeOf_spec] at lt
            omega

private def parts (d : Nat) (o : Opaque) (xs : List (Pattern × Check.Ty)) (i n : Nat) :
    M Std.Legacy.Range :=
  forIn xs ([i:n] : Std.Legacy.Range) fun x r =>
    match Std.Stream.next? r with
    | none => pure (.done r)
    | some (j,r') => do
      Check.letPatternAt d x.1 x.2 (o.component j)
      return .yield r'

variable {s z : St} {d : Nat} {p : Pattern} {t : Check.Ty} {o : Opaque}

private theorem partsRun
    (ih : ∀ {a b : St} {p t o}, a.structLets = false → (Check.letPatternAt d p t o).run a = .ok ((),b) →
      b = (writes d p t o).foldl push a ∧ (writes d p t o).map Write.origin = origins p)
    {xs : List (Pattern × Check.Ty)} {i n r}
    (len : i + xs.length ≤ n) (run : (parts d o xs i n).run s = .ok (r,z)) (plain : s.structLets = false) :
    let ws := (xs.zipIdx i).flatMap fun ((p,t),j) => writes d p t (o.component j)
    z = ws.foldl push s ∧ ws.map Write.origin = (xs.map Prod.fst).flatMap origins := by
  dsimp only
  induction xs generalizing i s with
  | nil => cases run; exact ⟨rfl,rfl⟩
  | cons x xs more =>
    have next : Std.Stream.next? ([i:n] : Std.Legacy.Range) = some (i,[i+1:n]) := by
      have lt : i < n := by simp at len; omega
      simp [Std.Stream.next?,lt]
    unfold parts at run
    rw [List.forIn_cons,next,bind_assoc] at run
    obtain ⟨⟨⟩,a,head,tail⟩ := bindRun run
    simp only [pure_bind] at tail
    have nextPlain := (((Pass.step d).letPatternAt _ _ _).run (b := true) head).structLets.trans plain
    specialize more (s := a) (i := i+1) (by simp at len; omega) tail nextPlain
    obtain ⟨eq,origin⟩ := ih plain head
    simp only [List.zipIdx_cons,List.flatMap_cons,List.map_append,List.map_cons,
      List.foldl_append,← eq,origin]
    exact ⟨more.1,congrArg _ more.2⟩

theorem patternTrace (plain : s.structLets = false) (run : (Check.letPatternAt d p t o).run s = .ok ((),z)) :
    z = (writes d p t o).foldl push s ∧ (writes d p t o).map Write.origin = origins p := by
  induction d generalizing s z p t o with
  | zero => rw [Check.letPatternAt] at run; contradiction
  | succ d ih =>
    obtain ⟨k,sp⟩ := p
    cases k <;> rw [Check.letPatternAt.eq_def] at run <;> dsimp only at run <;> try contradiction
    case path q =>
      split at run
      · cases run; rw [origins]; exact ⟨rfl,rfl⟩
      · contradiction
    case wild => cases run; rw [origins]; exact ⟨rfl,rfl⟩
    case named =>
      rw [StateT.run_bind,StateT.run_get,pure_bind] at run
      simp only [plain,Bool.false_eq_true,↓reduceIte] at run
      contradiction
    case tuple ps =>
      split at run
      · rename_i ts ty
        cases t <;> simp only [Check.tupleTys?,Option.some.injEq] at ty <;> try contradiction
        subst ts
        split at run
        · contradiction
        · rename_i len
          simp at len
          obtain ⟨_,a,slot,rest⟩ := bindRun run
          cases slot
          obtain ⟨r,b,sub,last⟩ := bindRun rest
          cases last
          have subtrace := partsRun (i := 0) (n := ps.length) ih (by simp [Nat.min_le_left]) sub plain
          dsimp only at subtrace
          rw [List.map_fst_zip (Nat.le_of_eq len.symm)] at subtrace
          rw [writes,List.foldl_cons,List.map_cons,origins]
          exact ⟨subtrace.1,congrArg _ subtrace.2⟩
      · obtain ⟨_,_,_,bad⟩ := bindRun run
        contradiction

theorem patternRun (plain : s.structLets = false) (run : (Check.letPatternAt d p t o).run s = .ok ((),z)) :
    z = (writes d p t o).foldl push s := (patternTrace plain run).1

theorem patternVisible (plain : s.structLets = false) (run : (Check.letPatternAt d p t o).run s = .ok ((),z)) (name : String) :
    visible z name =
      match (writes d p t o).reverse.find? (fun w => w.origin.name == name) with
      | some w => some (w.ty,w.info)
      | none => visible s name := by
  rw [patternRun plain run,latest]

/-- The state just before the writes and their source. Keep the result of
a negative action probe, since it can still record a receiver. -/
inductive Introduced (d : Nat) (p : Pattern) (e : SExpr) (want : Option Check.Ty)
    (s : St) : Bool → St → List Write → Prop where
  | value {v a b}
      (probe : (Check.actionCallAt d e).run s = .ok (none,a))
      (rhs : (Check.exprAt d e want).run a = .ok (v,b))
      (pattern : (writes d p v.ty v.plain).map Write.origin = origins p) :
      Introduced d p e want s false b (writes d p v.ty v.plain)
  | choice {c sp name path arg v t a}
      (draw : ∃ n, e.k = .call (.mk (.path c) sp) [.mk n arg])
      (one : Check.pathText c = "one_of")
      (rhs : (Check.exprAt d arg (want.map Check.Ty.set)).run s = .ok (v,a))
      (set : v.ty = .set t) (pat : p = .mk (.path name) path) :
      Introduced d p e want s false a [⟨.source (Check.pathText name),t,.none⟩]
  | action {call a b name sp}
      (probe : (Check.actionCallAt d e).run s = .ok (some call,a))
      (edge : (Check.addStep call.key).run a = .ok ((),b))
      (pat : p = .mk (.path name) sp) :
      Introduced d p e want s true b [⟨.source (Check.pathText name),call.state,
        b.plainReturns.getD call.key .none⟩]
  | destruct {call a b}
      (probe : (Check.actionCallAt d e).run s = .ok (some call,a))
      (edge : (Check.addStep call.key).run a = .ok ((),b))
      (notPath : ∀ q sp, p ≠ .mk (.path q) sp)
      (tuple : (Check.tupleTys? call.state).isSome = true)
      (pattern : (writes d p call.state (b.plainReturns.getD call.key .none)).map
        Write.origin = origins p) :
      Introduced d p e want s true b
        (⟨.step,call.state,.none⟩ :: writes d p call.state (b.plainReturns.getD call.key .none))

private def ordinary (d : Nat) (p : Pattern) (e : SExpr) (want : Option Check.Ty) : M Unit := do
  if let some call ← Check.actionCallAt d e then
    Check.addStep call.key
    if let .mk (.path name) _ := p then
      Check.bind (Check.pathText name) call.state ((← get).plainReturns.getD call.key .none)
      return
    if (Check.tupleTys? call.state).isNone then Check.err p.sp "a step binds a name"
    Check.bind "(step)" call.state
    Check.letPatternAt d p call.state ((← get).plainReturns.getD call.key .none)
    return
  let v ← Check.exprAt d e want
  Check.letPatternAt d p v.ty v.plain

private theorem ordinaryRun {e want} (plain : s.structLets = false) (run : (ordinary d p e want).run s = .ok ((),z)) :
    ∃ bound a ws, Introduced d p e want s bound a ws ∧ z = ws.foldl push a := by
  unfold ordinary at run
  obtain ⟨call,b,probe,next⟩ := bindRun run
  have first := (((Pass.step d).actionCallAt _).run (b := true) probe).structLets.trans plain
  cases call with
  | none =>
    obtain ⟨v,a,rhs,pat⟩ := bindRun next
    have second := (((Pass.step d).exprAt _ _).run (b := true) rhs).structLets.trans first
    exact ⟨_,_,_,.value probe rhs (patternTrace second pat).2,patternRun second pat⟩
  | some call =>
    obtain ⟨_,a,edge,rest⟩ := bindRun next
    have second := ((Pass.Safe.addStep _).run (b := true) edge).structLets.trans first
    dsimp only at rest
    split at rest
    · refine ⟨_,_,_,.action probe edge rfl,?_⟩
      cases rest
      rfl
    · rename_i miss
      split at rest
      · contradiction
      · rename_i tuple
        obtain ⟨_,_,slot,body⟩ := bindRun rest
        have plainSlot : _ := (Pass.Safe.bind _ _ _).run (b := true) slot
        have flag := plainSlot.structLets.trans second
        cases slot
        rw [StateT.run_bind,StateT.run_get,pure_bind] at body
        obtain ⟨_,_,pat,last⟩ := bindRun body
        cases last
        exact ⟨_,_,_,.destruct probe edge miss (by simpa [Option.isSome_iff_ne_none] using tuple)
          (patternTrace flag pat).2,patternRun flag pat⟩

theorem annotationPass {ann : Option TypeExpr} {w u}
    (read : (ann.mapM (Check.tyAt d)).run s = .ok (w,u)) : Pass.Effect true s u := by
  cases ann with
  | none => cases read; exact .refl _
  | some te =>
    rw [Option.mapM_some,← bind_pure_comp] at read
    obtain ⟨_,_,ty,ret⟩ := bindRun read
    cases ret
    exact ((Pass.step d).tyAt te).run ty

theorem stepRun {ann e sp} (plain : s.structLets = false)
    (run : (Check.stepStmtAt (d+1) (.let_ p ann e sp)).run s = .ok ((),z)) :
    ∃ w u bound a ws, (ann.mapM (Check.tyAt d)).run s = .ok (w,u) ∧
      Introduced d p e w u bound a ws ∧ z = ws.foldl push a := by
  rw [Check.stepStmtAt] at run
  obtain ⟨w,u,annot,h⟩ := bindRun run
  have nextPlain := (annotationPass annot).structLets.trans plain
  refine ⟨w,u,?_⟩
  suffices ∃ bound a ws, Introduced d p e w u bound a ws ∧ z = ws.foldl push a by
    obtain ⟨bound,a,ws,intro,eq⟩ := this
    exact ⟨bound,a,ws,annot,intro,eq⟩
  dsimp only at h
  generalize he : e.k = kind at h
  split at h
  · rename_i c pos args
    split at h
    · rename_i one
      obtain ⟨_,b,check,set⟩ := bindRun h
      split at set
      · rename_i n arg
        cases n with
        | some _ => contradiction
        | none =>
          cases check
          obtain ⟨v,a,rhs,result⟩ := bindRun set
          split at result
          · rename_i t ty
            split at result
            · refine ⟨_,_,_,.choice ⟨_,he⟩ (eq_of_beq one) rhs ty rfl,?_⟩
              cases result; rfl
            · contradiction
          · obtain ⟨_,_,_,bad⟩ := bindRun result
            contradiction
      · contradiction
    · exact ordinaryRun nextPlain h
  · exact ordinaryRun nextPlain h

open TypedTLA

def origin {Φ : FnTyEnv} : BindingWrite Φ → BindingOrigin
  | .alias o _ | .define o _ => o

private theorem mapChildren {α β γ : Type} {f : α → Except String (List β)}
    {g : α → List γ} {project : β → γ} {xs : List α} {ys : List (List β)}
    (children : ∀ x y, f x = .ok y → y.map project = g x) (ok : xs.mapM f = .ok ys) :
    ys.flatten.map project = xs.flatMap g := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases h : f x with
    | error _ => rw [h] at ok; contradiction
    | ok y =>
      cases tail : xs.mapM f with
      | error _ => rw [h] at ok; simp only [tail,Bind.bind,Except.bind] at ok; contradiction
      | ok rest =>
        simp only [h,tail,Bind.bind,Except.bind] at ok
        cases ok
        rw [List.flatten_cons,List.map_append,children x y h,ih tail,List.flatMap_cons]

variable {Φ : FnTyEnv} {c : Cx} {root : Option Var} {k : Nat} {τ : Ty} {v : Open Φ τ}

/-- Every successful binding plan has exactly the source's writes,
independently of the choice of target names, layouts and fuel. -/
theorem targetOrigins {ws : List (BindingWrite Φ)}
    (ok : bindingWrites k c root p t τ v = .ok ws) :
    ws.map origin = origins p := by
  induction k generalizing root p t τ ws with
  | zero => rw [bindingWrites] at ok; contradiction
  | succ k ih =>
    obtain ⟨kind,sp⟩ := p
    cases kind <;> rw [bindingWrites.eq_def] at ok <;> dsimp only at ok <;> try contradiction
    case path => cases ok; rw [origins]; rfl
    case wild => cases ok; rw [origins]; rfl
    case named path fields rest =>
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i fs _
      cases lay : fs.mapM (c.lay ·.ty) with
      | error _ => rw [lay] at ok; contradiction
      | ok ts =>
        rw [lay] at ok
        simp only [Bind.bind,Except.bind] at ok
        split at ok
        · contradiction
        · rename_i ys sub
          cases ok
          rw [origins]
          refine mapChildren ?_ sub
          rintro ⟨x,q⟩ ys h
          dsimp only at h ⊢
          split at h <;> try contradiction
          cases q with
          | some p => exact ih h
          | none => simpa [origins,Check.pathText] using ih h
    case tuple ps =>
      split at ok
      · rename_i cs
        split at ok
        · contradiction
        · rename_i same
          simp at same
          cases lay : cs.mapM c.lay with
          | error _ => rw [lay] at ok; contradiction
          | ok ts =>
            rw [lay] at ok
            simp only [Bind.bind,Except.bind] at ok
            split at ok
            · contradiction
            · rename_i ys sub
              cases ok
              rw [List.map_cons,origins]
              have parts := mapChildren (g := fun q : (Pattern × Check.Ty) × Nat => origins q.1.1)
                (project := origin) (fun _ _ h => ih h) sub
              rw [← List.flatMap_map Prod.fst (fun x : Pattern × Check.Ty => origins x.1),
                List.zipIdx_map_fst, ← List.flatMap_map,
                List.map_fst_zip (Nat.le_of_eq same)] at parts
              rw [parts]
              cases root <;> rfl
      · contradiction

def planOrigins (bound : Bool) (p : Pattern) :=
  match bound,p with
  | true,.mk (.path _) _ => origins p
  | true,_ => BindingOrigin.step :: origins p
  | false,_ => origins p

theorem introducedOrigins {e want bound a ws} (h : Introduced d p e want s bound a ws) :
    ws.map Write.origin = planOrigins bound p := by
  cases h with
  | value _ _ h => exact h
  | choice _ _ _ _ eq => subst p; rw [planOrigins,origins]; rfl
  | action _ _ eq => subst p; rw [planOrigins,origins]; rfl
  | destruct _ _ miss _ h =>
    rw [List.map_cons,h]
    unfold planOrigins
    split
    · exact (miss _ _ rfl).elim
    · rfl
    · contradiction

/-- The actual plan, including the step alias, installs its writes in
the same order. In particular no arbitrary suffix context is involved. -/
theorem planRun {x : Var} {bound} {r : PRes Φ}
    (ok : matchBinding k c bound x p t τ = .ok r) :
    ∃ ws : List (BindingWrite Φ), ws.map origin = planOrigins bound p ∧
      r.cx = { c with locals := ws.foldl (fun ls w => w.localEntry :: ls) c.locals } ∧
      r.lets = ws.filterMap BindingWrite.toLet := by
  unfold matchBinding at ok
  cases h : bindingWrites (Φ := Φ) k c (some x) p t τ (fun _ => varAt x τ) with
  | error _ => rw [h] at ok; contradiction
  | ok ws =>
    rw [h] at ok
    have originsEq := targetOrigins h
    simp only [Bind.bind,Except.bind,pure,Except.pure] at ok
    cases ok
    cases bound with
    | false => exact ⟨ws,originsEq,rfl,rfl⟩
    | true =>
      obtain ⟨kind,sp⟩ := p
      cases kind
      case path => exact ⟨ws,originsEq,rfl,rfl⟩
      all_goals exact ⟨.alias .step x :: ws,congrArg (BindingOrigin.step :: ·) originsEq,rfl,rfl⟩

private theorem localLatest (ws : List (BindingWrite Φ)) (ls : List (String × Var)) (name : String) :
    (ws.foldl (fun ls w => w.localEntry :: ls) ls).lookup name =
      match ws.reverse.find? (fun w => (origin w).name == name) with
      | some w => some w.localEntry.2
      | none => ls.lookup name := by
  induction ws generalizing ls with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.find?_append]
    cases ws.reverse.find? (fun w => (origin w).name == name) with
    | some _ => rfl
    | none =>
      have eq : w.localEntry.1 = (origin w).name := by cases w <;> rfl
      have pair : w.localEntry = ((origin w).name,w.localEntry.2) := by rw [← eq]
      rw [pair,List.lookup_cons]
      by_cases h : name = (origin w).name
      · simp [h]
      · simp [beq_eq_false_iff_ne.mpr h,Ne.symm h]

/-- A local read after a binding either passes through both scopes, or
reads the same last write in both. Layout agreement is separate from
this name and slot correspondence. -/
def SameRead (s z : St) (c next : Cx) (os : List BindingOrigin) (name : String) : Prop :=
  match os.reverse.find? (fun o => o.name == name) with
  | none => visible z name = visible s name ∧ next.locals.lookup name = c.locals.lookup name
  | some o => o.name = name ∧ ∃ t info x, visible z name = some (t,info) ∧
      next.locals.lookup name = some x

theorem planReads {ws : List Write} {bound x} {r : PRes Φ}
    (post : z = ws.foldl push s) (order : ws.map Write.origin = planOrigins bound p)
    (plan : matchBinding k c bound x p t τ = .ok r) (name : String) :
    SameRead s z c r.cx (planOrigins bound p) name := by
  obtain ⟨ts,originsEq,ctx,_⟩ := planRun plan
  have src := congrArg (fun os => os.reverse.find? (fun o => o.name == name)) order.symm
  have dst := congrArg (fun os => os.reverse.find? (fun o => o.name == name)) originsEq.symm
  simp only [← List.map_reverse,List.find?_map,Function.comp_def] at src dst
  unfold SameRead
  rw [ctx,post,latest]
  dsimp only
  rw [localLatest]
  cases a : ws.reverse.find? (fun w => w.origin.name == name) <;>
    cases b : ts.reverse.find? (fun w => (origin w).name == name) <;>
    rw [a] at src <;> rw [b,src] at dst <;> try contradiction
  · rw [src]; exact ⟨rfl,rfl⟩
  · rw [src]
    have found := List.find?_some a
    exact ⟨eq_of_beq found,_,_,_,rfl,rfl⟩

theorem valueReads {x t' τ'} {r : PRes Φ} (plain : s.structLets = false)
    (pat : (Check.letPatternAt d p t o).run s = .ok ((),z))
    (plan : matchBinding k c false x p t' τ' = .ok r) (name : String) :
    SameRead s z c r.cx (origins p) name := by
  obtain ⟨post,order⟩ := patternTrace plain pat
  exact planReads (p := p) (bound := false) post order plan name

theorem actionReads {x e w u bound ws} {r : PRes Φ}
    (h : Introduced d p e w u bound s ws) (post : z = ws.foldl push s)
    (plan : matchBinding k c bound x p t τ = .ok r) (name : String) :
    SameRead s z c r.cx (planOrigins bound p) name :=
  planReads post (introducedOrigins h) plan name

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyBindings
