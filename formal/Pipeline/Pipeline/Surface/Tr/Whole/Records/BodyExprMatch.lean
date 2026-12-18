import Pipeline.Surface.Tr.Whole.Records.BodyExprPaths
import Pipeline.Surface.Tr.Whole.Records.BodyExprPairs
import Pipeline.Surface.Tr.Families.Flat
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardCheck

/-! F0019, #440. A match may check an arm out of order. Keep its index
and the scopes in checker order, then restore source order for coverage. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V IPat)
open BodyHistory (bindRun scopeRun)

abbrev ArmRow := Nat × IPat × V

def armBody : Arm → SExpr | .mk _ e _ => e

def armPattern : Arm → _root_.Surface.Pattern | .mk p _ _ => p

def armProbe (arms : List Arm) : Check.M (Option Nat) :=
  (List.range arms.length).findM? fun i => do return !(← Check.needsContext (armBody arms[i]!))

def armOrder (arms : List Arm) (b : St) (w : Option Check.Ty) (order : List Nat) : Prop :=
  let source := List.range arms.length
  (order = source ∧ (w ≠ none ∨ (armProbe arms).run b = .ok (none,b))) ∨
  ∃ i, w = none ∧ (armProbe arms).run b = .ok (some i,b) ∧
    order = i :: source.filter (· != i)

/-- No padding from getElem! can enter the schedule, and each index
occurs once even when several bodies are syntactically identical. -/
theorem armOrder.perm {arms b w order} (h : armOrder arms b w order) :
    order.Perm (List.range arms.length) := by
  rcases h with ⟨rfl,_⟩ | ⟨i,_,pick,rfl⟩
  · exact .refl _
  have mem := (contextIndexRun (fun j => armBody arms[j]!) pick).2 i rfl
  rw [← List.nodup_range.erase_eq_filter]
  exact (List.perm_cons_erase mem).symm

/-- Each branch starts in a new checker scope. The pattern supplies
the body's input state, and leave supplies the next arm's input. -/
inductive ArmSteps (d : Nat) (arms : List Arm) (input target : Check.Ty) :
    St → List Nat → Option Check.Ty → St → List ArmRow → Prop where
  | nil {b w} : ArmSteps d arms input target b [] w b []
  | cons {b a u m n z i is w pat y rows}
      (entered : Check.enter.run b = .ok ((),a))
      (pattern : (Check.patternAt d (armPattern arms[i]!) input none).run a = .ok (pat,u))
      (checked : (Check.exprAt d (armBody arms[i]!) w).run u = .ok (y,m))
      (left : Check.leave.run m = .ok ((),n))
      (layout : LayoutEq y.ty target)
      (tail : ArmSteps d arms input target n is (some (inferred w y)) z rows) :
      ArmSteps d arms input target b (i::is) w z ((i,pat,y)::rows)

def sourceRows (arms : List Arm) (rows : List ArmRow) : List ArmRow :=
  (List.range arms.length).filterMap fun i => rows.find? (·.1 == i)

def ArmSchedule (d : Nat) (arms : List Arm) (input : Check.Ty) (sp : Span)
    (b : St) (w : Option Check.Ty) (v : V) (z : St) : Prop :=
  ∃ order rows a, armOrder arms b w order ∧ ArmSteps d arms input v.ty b order w a rows ∧
    (Check.exhaustive input ((sourceRows arms rows).map (·.2.1)) sp).run a = .ok ((),z) ∧
    v.plain = ((sourceRows arms rows).head?.map (·.2.2.plain)).getD .none

variable {d i : Nat} {arms : List Arm} {input : Check.Ty} {sp : Span} {b z : St}
  {w first : Option Check.Ty} {v : V} {indices : List Nat} {out : List ArmRow}

private def armLoop (d : Nat) (arms : List Arm) (input : Check.Ty) (sp : Span)
    (indices : List Nat) (w first : Option Check.Ty) (out : List ArmRow) : Check.M V := do
  let mut t := w
  let mut first := first
  let mut out := out
  for i in indices do
    -- Keep the checker's pair elimination until armCons exposes this arm.
    let (.mk pat body _, guardExpr) := (arms[i]!, (none : Option SExpr))
    let (pv, bvv) ← Check.scope do
      let pv ← Check.patternAt d pat input none
      if let some g := guardExpr then
        discard <| Check.exprAt d g (some .bool)
      let bvv ← Check.exprAt d body t
      return (pv, bvv)
    if t.isNone then
      first := some bvv.ty
      t := some (Check.siblingTy bvv.ty)
    out := out ++ [(i, pv, bvv)]
  if let some f := first then
    t := some (Check.joinSiblings f (out.map (·.2.2.ty)))
  let sorted := sourceRows arms out
  Check.exhaustive input (sorted.map (·.2.1)) sp
  let some rt := t | Check.err sp "a `match` needs an arm"
  return { ty := rt, plain := (sorted.head?.map (·.2.2.plain)).getD .none }

private theorem armCons
    (run : (armLoop d arms input sp (i::indices) w first out).run b = .ok (v,z)) :
    ∃ a u m n pat y, Check.enter.run b = .ok ((),a) ∧
      (Check.patternAt d (armPattern arms[i]!) input none).run a = .ok (pat,u) ∧
      (Check.exprAt d (armBody arms[i]!) w).run u = .ok (y,m) ∧
      Check.leave.run m = .ok ((),n) ∧
      (armLoop d arms input sp indices (some (inferred w y))
        (if w.isNone then some y.ty else first) (out ++ [(i,pat,y)])).run n = .ok (v,z) := by
  unfold armLoop at *
  cases eq : arms[i]! with
  | mk p e s =>
    simp only [List.forIn_cons,eq,bind_assoc] at run
    obtain ⟨⟨pat,y⟩,n,one,tail⟩ := bindRun run
    obtain ⟨a,m,entered,both,left⟩ := scopeRun one
    obtain ⟨_,u,test,body⟩ := bindRun both
    obtain ⟨_,_,checked,ret⟩ := bindRun body
    cases ret
    exact ⟨a,u,m,n,pat,y,entered,test,checked,left,by
      cases w <;> simp only [Option.isNone_none,Option.isNone_some,Bool.false_eq_true,
        ↓reduceIte,pure_bind] at tail <;> exact tail⟩

private theorem checkedArms
    (seed : ∀ f, first = some f → w = some (Check.siblingTy f))
    (run : (armLoop d arms input sp indices w first out).run b = .ok (v,z)) :
    (∀ t, w = some t → LayoutEq t v.ty) ∧
    ∃ rows a, ArmSteps d arms input v.ty b indices w a rows ∧
      (Check.exhaustive input ((sourceRows arms (out ++ rows)).map (·.2.1)) sp).run a =
        .ok ((),z) ∧
      v.plain = ((sourceRows arms (out ++ rows)).head?.map (·.2.2.plain)).getD .none := by
  induction indices generalizing b w first out with
  | nil =>
    simp only [armLoop,List.forIn_nil,pure_bind] at run
    cases first with
    | none =>
      obtain ⟨⟨⟩,_,cover,ret⟩ := bindRun run
      cases w with
      | none => contradiction
      | some t =>
        cases ret
        exact ⟨by intro t eq; cases eq; exact fun _ _ => rfl,
          [],b,.nil,by simpa using cover,by simp⟩
    | some f =>
      cases seed f rfl
      obtain ⟨⟨⟩,_,cover,ret⟩ := bindRun run
      cases ret
      refine ⟨?_,[],b,.nil,by simpa using cover,by simp⟩
      intro t eq
      cases eq
      exact fun _ _ => siblingLayout.trans joinLayout.symm
  | cons i is ih =>
    obtain ⟨a,u,m,n,p,y,entered,test,checked,left,tail⟩ := armCons run
    have next : ∀ f, (if w.isNone then some y.ty else first) = some f →
        some (inferred w y) = some (Check.siblingTy f) := by
      cases w with
      | none => intro f h; cases h; rfl
      | some t => exact fun f h => seed f h
    obtain ⟨same,rows,last,rest,cover,plain⟩ := ih next tail
    have layout := same _ rfl
    refine ⟨?_,(i,p,y)::rows,last,.cons entered test checked left
      (fun st k => (inferredLayout checked st k).trans (layout st k)) rest,?_⟩
    · intro t eq
      subst w
      exact layout
    · simpa only [List.append_assoc,List.singleton_append] using And.intro cover plain

/-- The checker shares the arm loop with guarded matches. For an ordinary
match each lookup has no guard, including the default at an invalid index. -/
theorem plainArmAt (arms : List Arm) (i : Nat) :
    (arms.map (fun a => (a,(none : Option SExpr))))[i]! = (arms[i]!,none) := by
  rw [List.getElem!_eq_getElem?_getD,List.getElem!_eq_getElem?_getD,List.getElem?_map]
  cases arms[i]? <;> rfl

theorem matchRun {x : SExpr}
    (run : (Check.exprBodyAt (d+1) (.mk (.match_ x arms) sp) w).run b = .ok (v,z)) :
    ∃ y a, (Check.exprAt d x none).run b = .ok (y,a) ∧ ArmSchedule d arms y.ty sp a w v z := by
  rw [Check.exprBodyAt.eq_def] at run
  have unguarded (xs : List ArmRow) : xs.filter (fun _ => true) = xs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [_root_.Surface.Expr.k,List.length_map,plainArmAt,Option.isNone_none,
    unguarded] at run
  obtain ⟨y,a,scrut,rest⟩ := bindRun run
  refine ⟨y,a,scrut,?_⟩
  have schedule {indices} (order : armOrder arms a w indices)
      (loop : (armLoop d arms y.ty sp indices w none []).run a = .ok (v,z)) :
      ArmSchedule d arms y.ty sp a w v z := by
    obtain ⟨_,rows,last,steps,cover,plain⟩ := checkedArms (by simp) loop
    exact ⟨indices,rows,last,order,steps,cover,plain⟩
  cases w with
  | some t =>
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte] at rest
    exact schedule (.inl ⟨rfl,.inl (by simp)⟩) rest
  | none =>
    simp only [Option.isNone_none,↓reduceIte] at rest
    obtain ⟨choice,u,pick,loop⟩ := bindRun rest
    have same : armProbe arms = ((List.range arms.length).findM? fun i => do
        let .mk _ body _ := arms[i]!
        return !(← Check.needsContext body)) := by
      unfold armProbe
      congr 1
      funext i
      cases arms[i]! <;> rfl
    have probe : (armProbe arms).run a = .ok (choice,u) := same.symm ▸ pick
    cases (contextIndexRun (fun j => armBody arms[j]!) probe).1
    cases choice with
    | none =>
      exact schedule (.inl ⟨rfl,.inr probe⟩) loop
    | some i =>
      exact schedule (.inr ⟨i,rfl,probe,rfl⟩) loop

section
variable {a u : St} {target : Check.Ty}

private theorem armBind {α β : Type} {x : Check.M α} {k : α → Check.M β} {r : α} {q : β}
    (run : x.run b = .ok (r,a)) (next : (k r).run a = .ok (q,z)) :
    (x >>= k).run b = .ok (q,z) := by
  rw [StateT.run_bind,run]
  exact next

private theorem armScope {α : Type} {x : Check.M α} {r : α}
    (entered : Check.enter.run b = .ok ((),a))
    (hit : x.run a = .ok (r,u)) (left : Check.leave.run u = .ok ((),z)) :
    (Check.scope x).run b = .ok (r,z) := by
  unfold Check.scope
  refine armBind entered (armBind (r := r) (a := u) ?_ (armBind left rfl))
  change tryCatch (x.run a) _ = _
  rw [hit]
  rfl

private theorem ArmSteps.loop {rows}
    (steps : ArmSteps d arms input target b indices w a rows)
    (ready : indices ≠ [] ∨ w ≠ none)
    (cover : (Check.exhaustive input ((sourceRows arms (out ++ rows)).map (·.2.1)) sp).run a =
      .ok ((),z)) :
    ∃ y, (armLoop d arms input sp indices w first out).run b = .ok (y,z) := by
  induction steps generalizing first out with
  | nil =>
    simp only [armLoop,List.forIn_nil,pure_bind]
    rw [List.append_nil] at cover
    obtain ⟨t,rfl⟩ := Option.ne_none_iff_exists'.mp (ready.resolve_left (by simp))
    cases first <;> exact ⟨_,armBind cover rfl⟩
  | @cons b a u m j z i is w pat y rows entered pattern checked left layout tail ih =>
    obtain ⟨v,next⟩ := ih (first := if w.isNone then some y.ty else first)
      (out := out ++ [(i,pat,y)]) (.inr (by simp)) (by simpa [List.append_assoc] using cover)
    refine ⟨v,?_⟩
    unfold armLoop at *
    cases eq : arms[i]! with
    | mk p e s =>
      rw [eq] at pattern checked
      simp only [List.forIn_cons,eq,bind_assoc]
      refine armBind (r := (pat,y)) (armScope entered
        (armBind pattern (armBind checked rfl)) left) ?_
      cases w <;> simp only [Option.isNone_none,Option.isNone_some,Bool.false_eq_true,
        ↓reduceIte,pure_bind] <;> exact next

/-- The schedule retains the actual checker exit even though it
only records layout agreement for each branch result. Reconstruct the
return value from the loop instead of assuming its precise type. -/
theorem ArmSchedule.exit {x : SExpr} {y : V}
    (schedule : ArmSchedule d arms y.ty sp a w v z)
    (child : (Check.exprAt d x none).run b = .ok (y,a)) (live : arms ≠ []) :
    ∃ result, (Check.exprBodyAt (d+1) (.mk (.match_ x arms) sp) w).run b = .ok (result,z) := by
  obtain ⟨order,rows,m,route,steps,cover,_⟩ := schedule
  have nonempty : order ≠ [] := by
    intro empty
    have len := route.perm.length_eq
    rw [empty,List.length_nil,List.length_range] at len
    exact live (List.length_eq_zero_iff.mp len.symm)
  obtain ⟨result,loop⟩ := steps.loop (out := []) (first := none) (.inl nonempty) cover
  refine ⟨result,?_⟩
  rw [Check.exprBodyAt.eq_def]
  have unguarded (xs : List ArmRow) : xs.filter (fun _ => true) = xs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [_root_.Surface.Expr.k,List.length_map,plainArmAt,Option.isNone_none,unguarded]
  refine armBind child ?_
  have same : armProbe arms = ((List.range arms.length).findM? fun i => do
      let .mk _ body _ := arms[i]!
      return !(← Check.needsContext body)) := by
    unfold armProbe
    congr 1
    funext i
    cases arms[i]! <;> rfl
  rcases route with ⟨rfl,has | picked⟩ | ⟨i,rfl,picked,rfl⟩
  · obtain ⟨t,rfl⟩ := Option.ne_none_iff_exists'.mp has
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    exact loop
  · cases w with
    | some => simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte]; exact loop
    | none =>
      simp only [Option.isNone_none,↓reduceIte]
      rw [same] at picked
      exact armBind picked loop
  · simp only [Option.isNone_none,↓reduceIte]
    rw [same] at picked
    exact armBind picked loop

end

theorem ArmSteps.rowIndices {ty rows}
    (steps : ArmSteps d arms input ty b indices w z rows) : rows.map Prod.fst = indices := by
  induction steps with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) ih

/-- The rows handed to exhaustiveness have exactly the source indices,
regardless of which arm provided the inferred type. -/
theorem sourceRows_indices {rows ty} (order : armOrder arms b w indices)
    (steps : ArmSteps d arms input ty b indices w z rows) :
    (sourceRows arms rows).map Prod.fst = List.range arms.length := by
  have perm : (rows.map Prod.fst).Perm (List.range arms.length) := by
    rw [steps.rowIndices]
    exact order.perm
  unfold sourceRows
  suffices ∀ is : List Nat, (∀ i ∈ is, i ∈ rows.map Prod.fst) →
      (is.filterMap fun i => rows.find? (·.1 == i)).map Prod.fst = is from
    this _ (fun _ h => perm.mem_iff.mpr h)
  intro is
  induction is with
  | nil => intro; rfl
  | cons i is ih =>
    intro present
    obtain ⟨row,mem,hit⟩ := List.mem_map.mp (present i List.mem_cons_self)
    have found : (rows.find? (·.1 == i)).isSome := List.find?_isSome.mpr ⟨row,mem,by simp [hit]⟩
    obtain ⟨r,eq⟩ := Option.isSome_iff_exists.mp found
    have index : r.1 = i := by simpa using (List.find?_some eq)
    simp only [List.filterMap_cons,eq,List.map_cons,index,ih (fun j h => present j (.tail _ h))]

/-- Retrieve an actual scoped check in source order. The full schedule
retains the prefix and suffix states across which this visit occurs. -/
theorem ArmSchedule.atIndex (h : ArmSchedule d arms input sp b w v z) (bound : i < arms.length) :
    ∃ s a u m n pat y hint, Check.enter.run s = .ok ((),a) ∧
      (Check.patternAt d (armPattern arms[i]!) input none).run a = .ok (pat,u) ∧
      (Check.exprAt d (armBody arms[i]!) hint).run u = .ok (y,m) ∧
      Check.leave.run m = .ok ((),n) ∧ LayoutEq y.ty v.ty := by
  obtain ⟨order,rows,last,orderEq,steps,done⟩ := h
  have mem := orderEq.perm.mem_iff.mpr (List.mem_range.mpr bound)
  clear orderEq done
  induction steps with
  | nil => contradiction
  | cons entered test checked left layout _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,_,_,_,_,_,_,_,entered,test,checked,left,layout⟩
    · exact ih rest

open Families

/-- An ordered match reads the scrutinee through the translator's
temporary. The body and pattern bindings see this extended environment. -/
def OrderedArms (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (t : Check.Ty) (σ τ : Ty)
    (n : Nat) (arms : List Arm) : Prop :=
  ∃ b, Matching.Ordered c.deeper t (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
    (Γ.extend (c.temp "ms") σ) τ n arms b

/-- The arm obligations at the actual scrutinee. When flat matching
runs but refuses, its error must be distinct from fuel exhaustion. -/
inductive ArmPlan (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (t : Check.Ty) (τ : Ty)
    (k : Nat) (arms : List Arm) : {σ : Ty} → Tm Φ Γ σ → Prop where
  | ordered {σ} {s : Tm Φ Γ σ} {msg}
      (absent : c.ctorInfo t = .error msg)
      (branches : OrderedArms Φ Γ c t σ τ (k+1) arms) : ArmPlan Φ Γ c t τ k arms s
  | flat {ctors : List Matching.Constructor} {pts : List Ty} {s : Tm Φ Γ (Matching.sum (ctors.zip pts))}
      (names : c.ctorInfo t = .ok ctors) (payloads : c.payloadTys t = .ok pts)
      (aligned : ctors.length = pts.length) (known : flatNames c t arms = true)
      (covered : Matching.Covered Φ c τ k arms Γ (ctors.zip pts)) :
      ArmPlan Φ Γ c t τ k arms s
  | retry {ctors : List Matching.Constructor} {pts : List Ty} {s : Tm Φ Γ (Matching.sum (ctors.zip pts))}
      (names : c.ctorInfo t = .ok ctors) (payloads : c.payloadTys t = .ok pts)
      (aligned : ctors.length = pts.length)
      (declined : flatNames c t arms = false ∨ ∃ msg, msg ≠ exhausted ∧
        trArms (k+1) Φ Γ c t τ (generated "m") (generated "p") arms (ctors.zip pts) s =
          .error msg)
      (branches : OrderedArms Φ Γ c t (Matching.sum (ctors.zip pts)) τ (k+1) arms) :
      ArmPlan Φ Γ c t τ k arms s

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {k : Nat} {t : Check.Ty} {σ τ : Ty}
  {s : Tm Φ Γ σ}

private theorem refusal {msg} (h : c.ctorInfo t = .error msg) : msg ≠ exhausted := by
  unfold Cx.ctorInfo at h
  repeat' first | split at h | contradiction | solve | cases h; decide

theorem ArmPlan.translate {x : SExpr} (h : ArmPlan Φ Γ c t τ k arms s)
    (plain : c.wantAtRec c.unit sp = none) (result : c.tyAt sp = .ok τ)
    (recorded : c.checkTy x.sp = .ok t) (child : tr (k+1) Φ Γ c x = .ok ⟨σ,s⟩) :
    ∃ r, tr (k+2) Φ Γ c (.mk (.match_ x arms) sp) = .ok ⟨τ,r⟩ := by
  cases h with
  | ordered absent branches =>
    obtain ⟨_,order⟩ := branches
    exact ⟨_,Matching.sequential plain result recorded child absent (refusal absent) order⟩
  | flat names payloads aligned known covered =>
    exact Matching.flat plain result recorded names payloads aligned child known covered
  | retry names payloads aligned declined branches =>
    obtain ⟨_,order⟩ := branches
    rcases declined with skipped | ⟨msg,finished,refused⟩
    · refine ⟨_,Matching.retry plain result recorded names payloads aligned child
        (msg := "translator: pattern requires ordered matching") ?_ (by decide) order⟩
      rw [trArms,skipped]
      rfl
    · exact ⟨_,Matching.retry plain result recorded names payloads aligned child refused finished order⟩

/-- Only bodies are needed for a Boolean match. Tests consume the next
arm, alternatives consume an expansion step, and a wildcard or name
stops without asking for any translation of its suffix. -/
inductive BoolArms (Φ : FnTyEnv) (Δ : TyEnv) (c : Cx) (τ : Ty) :
    Nat → List Arm → Prop where
  | empty {n} : BoolArms Φ Δ c τ (n+1) []
  | alternatives {n sp e asp rest} {ps : List _root_.Surface.Pattern} :
      BoolArms Φ Δ c τ n (ps.map (Arm.mk · e asp) ++ rest) →
      BoolArms Φ Δ c τ (n+1) (.mk (.mk (.or ps) sp) e asp :: rest)
  | wild {n sp e asp rest a} (body : trAt (n+1) Φ Δ c τ e = .ok a) :
      BoolArms Φ Δ c τ (n+2) (.mk (.mk .wild sp) e asp :: rest)
  | name {n sp e asp rest} {p : _root_.Surface.Path} {a}
      (short : p.segments.length ≤ 1)
      (body : trAt (n+1) Φ (Δ.extend (c.name (Check.pathText p)) .bool)
        (c.bind (Check.pathText p)) τ e = .ok a) :
      BoolArms Φ Δ c τ (n+2) (.mk (.mk (.path p) sp) e asp :: rest)
  | test {n b sp e asp rest a} (body : trAt (n+1) Φ Δ c τ e = .ok a)
      (later : BoolArms Φ Δ c τ (n+1) rest) :
      BoolArms Φ Δ c τ (n+2) (.mk (.mk (.bool b) sp) e asp :: rest)

theorem BoolArms.ordered {ino : Open Φ .bool} {x : Tm Φ Γ .bool}
    (read : ino Γ = .ok x) (h : BoolArms Φ Γ c τ k arms) :
    ∃ b, Matching.Ordered c .bool ino Γ τ k arms b := by
  induction h with
  | empty => exact ⟨_,.empty⟩
  | alternatives _ ih =>
    obtain ⟨_,more⟩ := ih
    exact ⟨_,.alternatives more⟩
  | wild body => exact ⟨_,Matching.wildcard body _ _⟩
  | @name n sp e asp rest p a short body =>
    have pat := BodyStmt.guardName (c := c) (v := ino) (s := sp) (n := n) (t := .bool) rfl short
    exact ⟨_,.stop (by intros; simp) pat (.bind read (.done body)) rfl⟩
  | @test n b sp e asp rest a body later ih =>
    obtain ⟨_,tail⟩ := ih
    let cond : Open Φ .bool := fun env => do
      return Tm.eq (← (← ino env).at? .bool "a boolean") (Tm.boolLit b)
    refine ⟨_,.test (r := ⟨cond,false,[],c⟩) (a := Tm.eq x (Tm.boolLit b))
      (by intros; simp) ?_ (.done body) rfl ?_ tail⟩
    · rw [matchPat]; rfl
    · change cond Γ = _
      unfold cond
      rw [read]
      rfl

/-- On a Boolean scrutinee the checker cannot select a constructor.
Keep the general constructor plan for other recorded types. -/
def ArmWork (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (t : Check.Ty) (τ : Ty)
    (k : Nat) (arms : List Arm) {σ : Ty} (s : Tm Φ Γ σ) : Prop :=
  match t with
  | .bool => BoolArms Φ (Γ.extend (c.temp "ms") .bool) c.deeper τ (k+1) arms
  | _ => ArmPlan Φ Γ c t τ k arms s

/-- A prefix of the actual arm loop. An out-of-order probe changes the
first expectation, so an arbitrary successful arm check is insufficient. -/
inductive Prefix (d : Nat) (arms : List Arm) (input : Check.Ty) :
    St → List Nat → Option Check.Ty → St → Option Check.Ty → Prop where
  | nil {b : St} {w : Option Check.Ty} : Prefix d arms input b [] w b w
  | cons {b : St} {a u m n} {i : Nat} {is} {w : Option Check.Ty} {p y s h}
      (enter : Check.enter.run b = .ok ((),a))
      (pattern : (Check.patternAt d (armPattern arms[i]!) input none).run a = .ok (p,u))
      (body : (Check.exprAt d (armBody arms[i]!) w).run u = .ok (y,m))
      (leave : Check.leave.run m = .ok ((),n))
      (next : Prefix d arms input n is (some (inferred w y)) s h) :
      Prefix d arms input b (i::is) w s h

/-- The body belongs to the original arm, including when translation
has expanded an alternative or selected a constructor out of order. -/
structure RowAt (d : Nat) (arms : List Arm) (input target : Check.Ty) (b : St)
    (w : Option Check.Ty) (p : Pattern) (e : SExpr) (a u : St) (hint : Option Check.Ty) : Prop where
  start : ∃ pre i post s asp, armOrder arms b w (pre ++ i :: post) ∧
    Prefix d arms input b pre w s hint ∧ arms[i]! = .mk p e asp ∧ Check.enter.run s = .ok ((),a)
  pattern : ∃ pat, (Check.patternAt d p input none).run a = .ok (pat,u)
  body : ∃ y m, (Check.exprAt d e hint).run u = .ok (y,m) ∧ LayoutEq y.ty target

private theorem ArmSteps.splitAtIndex {target rows}
    (h : ArmSteps d arms input target b indices w z rows) (mem : i ∈ indices) :
    ∃ pre post s hint a u, indices = pre ++ i :: post ∧ Prefix d arms input b pre w s hint ∧
      Check.enter.run s = .ok ((),a) ∧
      (∃ pat, (Check.patternAt d (armPattern arms[i]!) input none).run a = .ok (pat,u)) ∧
      ∃ y m, (Check.exprAt d (armBody arms[i]!) hint).run u = .ok (y,m) ∧ LayoutEq y.ty target := by
  induction h with
  | nil => contradiction
  | cons enter pattern body leave layout _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨[],_,_,_,_,_,rfl,.nil,enter,⟨_,pattern⟩,_,_,body,layout⟩
    obtain ⟨pre,post,s,hint,a,u,eq,start,rest⟩ := ih later
    exact ⟨_::pre,post,s,hint,a,u,congrArg (_ :: ·) eq,.cons enter pattern body leave start,rest⟩

theorem ArmSchedule.atArm {p e asp}
    (h : ArmSchedule d arms input sp b w v z) (mem : Arm.mk p e asp ∈ arms) :
    ∃ a u hint, RowAt d arms input v.ty b w p e a u hint := by
  obtain ⟨i,lt,hit⟩ := List.getElem_of_mem mem
  have eq : arms[i]! = .mk p e asp := by rw [getElem!_pos arms i lt,hit]
  obtain ⟨order,rows,last,perm,steps,_⟩ := h
  obtain ⟨pre,post,s,hint,a,u,rfl,start,enter,test,body⟩ :=
    steps.splitAtIndex (perm.perm.mem_iff.mpr (List.mem_range.mpr lt))
  rw [eq] at test body
  exact ⟨a,u,hint,⟨pre,i,post,s,asp,perm,start,eq,enter⟩,test,body⟩

/-- Only alternatives at the head of the queue expand. The checker
exports the first alternative's bindings to the one shared body. -/
inductive Alternative : Pattern → Pattern → Prop where
  | same {p} : Alternative p p
  | pick {p ps sp q} : Alternative p (.mk (.or ps) sp) → q ∈ ps → Alternative p q

def FromArms (arms : List Arm) (p : Pattern) (e : SExpr) : Prop :=
  ∃ original asp, Arm.mk original e asp ∈ arms ∧ Alternative original p

def Stops (c : Cx) (t : Check.Ty) : Pattern → Prop
  | .mk .wild _ => True
  | .mk (.path path) _ => path.segments.length ≤ 1 ∧ c.lookupCtor t path = none
  | _ => False

/-- Scanner facts for ordered value matching. The empty queue needs
one unit. A visited arm pays for its pattern and trAt in parallel. -/
inductive QueueScan (c : Cx) (t : Check.Ty) : Nat → List Arm → Prop where
  | empty {n} : QueueScan c t (n+1) []
  | expand {n ps sp e asp rest} :
      QueueScan c t n (ps.map (Arm.mk · e asp) ++ rest) →
      QueueScan c t (n+1) (.mk (.mk (.or ps) sp) e asp :: rest)
  | visit {n p e asp rest j}
      (single : ∀ ps sp, p ≠ Pattern.mk (.or ps) sp)
      (pattern : BodyLimits.pattern c false n t p = .ok ())
      (body : BodyLimits.AtTypeScan j c n e)
      (later : ¬ Stops c t p → QueueScan c t n rest) :
      QueueScan c t (n+1) (.mk p e asp :: rest)

theorem Stops.always {p n} {r : PRes Φ} {v : Open Φ σ}
    (stop : Stops c t p) (test : matchPat .testing n c.deeper p t σ v = .ok r) : r.isTrue = true := by
  cases n with
  | zero => rw [matchPat.eq_def] at test; contradiction
  | succ n =>
    obtain ⟨kind,s⟩ := p
    cases kind <;> simp only [Stops] at stop <;> try contradiction
    · rw [matchPat.eq_def] at test
      cases test; rfl
    · rename_i path
      have miss : ctorOf c.deeper t path = .ok none := by
        have h : c.deeper.lookupCtor t path = none := stop.2
        rw [ctorOf,h]; rfl
      rw [BodyStmt.guardName miss stop.1] at test
      cases test; rfl

theorem boundLets {ls : List (PLet Φ)} {body : Open Φ τ}
    (ready : BodyStmt.Ready ls Γ) (child : ∃ t, body (BodyStmt.letEnv ls Γ) = .ok t) :
    ∃ t, Matching.Bound body ls Γ t := by
  induction ls generalizing Γ with
  | nil => obtain ⟨_,hit⟩ := child; exact ⟨_,.done hit⟩
  | cons l ls ih =>
    obtain ⟨⟨_,read⟩,rest⟩ := ready
    obtain ⟨_,done⟩ := ih rest child
    exact ⟨_,.bind read done⟩

/-- Ordered matching needs a body only at a scanned head. Pattern
translation determines both the lets and whether to visit the tail. -/
def HeadReadyAt (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (t : Check.Ty) (σ τ : Ty)
    (source : Nat → Pattern → SExpr → Prop) : Prop :=
  ∀ {p e n j}, source (n+1) p e → (∀ ps sp, p ≠ Pattern.mk (.or ps) sp) →
    BodyLimits.pattern c false n t p = .ok () → BodyLimits.AtTypeScan j c n e →
    ∃ r : PRes Φ, matchPat .testing n c.deeper p t σ (fun _ => varAt (c.temp "ms") σ) = .ok r ∧
      (∃ a, r.cond (Γ.extend (c.temp "ms") σ) = .ok a) ∧
      ∃ b, Matching.Bound (fun Δ => trAt n Φ Δ r.cx τ e) r.lets (Γ.extend (c.temp "ms") σ) b

def HeadReady (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (t : Check.Ty) (σ τ : Ty)
    (arms : List Arm) : Prop :=
  HeadReadyAt Φ Γ c t σ τ (fun _ => FromArms arms)

/-- Retain the chosen source information at the remaining queue fuel.
Both expansions and ordinary tail steps consume a unit. -/
theorem QueueScan.orderedFrom (scan : QueueScan c t k arms)
    (source : Nat → Pattern → SExpr → Prop)
    (initial : ∀ p e asp, Arm.mk p e asp ∈ arms → source k p e)
    (skip : ∀ {n p e}, source (n+1) p e → source n p e)
    (child : ∀ {n ps sp e p}, source (n+1) (.mk (.or ps) sp) e → p ∈ ps → source n p e)
    (heads : HeadReadyAt Φ Γ c t σ τ source) : OrderedArms Φ Γ c t σ τ k arms := by
  suffices ∀ {n queue}, QueueScan c t n queue →
      (∀ p e asp, Arm.mk p e asp ∈ queue → source n p e) →
      OrderedArms Φ Γ c t σ τ n queue from
    this scan initial
  intro n queue q
  induction q with
  | empty => exact fun _ => ⟨_,.empty⟩
  | @expand n ps sp e asp rest _ ih =>
    intro fromQueue
    obtain ⟨b,done⟩ := ih (by
      intro p x s mem
      rcases List.mem_append.mp mem with alt | later
      · obtain ⟨a,hit,eq⟩ := List.mem_map.mp alt
        cases eq
        exact child (fromQueue _ _ _ List.mem_cons_self) hit
      · exact skip (fromQueue _ _ _ (.tail _ later)))
    exact ⟨_,.alternatives done⟩
  | visit single pattern body later ih =>
    intro fromQueue
    obtain ⟨r,test,⟨_,read⟩,_,ready⟩ :=
      heads (fromQueue _ _ _ List.mem_cons_self) single pattern body
    cases cond : r.isTrue with
    | true => exact ⟨_,.stop single test ready cond⟩
    | false =>
      have more := fun stop => Bool.false_ne_true (cond.symm.trans (Stops.always stop test))
      obtain ⟨_,tail⟩ := ih more (fun p e s mem => skip (fromQueue p e s (.tail _ mem)))
      exact ⟨_,.test single test ready cond read tail⟩

/-- The queue starts at k. Both skipping a head and expanding an
alternative spend a step before exposing the next source pattern. -/
theorem QueueScan.orderedWithin (scan : QueueScan c t k arms)
    (heads : HeadReadyAt Φ Γ c t σ τ (fun n p e => n ≤ k ∧ FromArms arms p e)) :
    OrderedArms Φ Γ c t σ τ k arms := by
  refine scan.orderedFrom (fun n p e => n ≤ k ∧ FromArms arms p e)
    (fun p e asp mem => ⟨Nat.le_refl _,p,asp,mem,.same⟩)
    (fun h => ⟨Nat.le_of_succ_le h.1,h.2⟩) ?_ heads
  rintro _ _ _ _ _ ⟨le,q,t,old,trail⟩ hit
  exact ⟨Nat.le_of_succ_le le,q,t,old,.pick trail hit⟩

theorem QueueScan.ordered (scan : QueueScan c t k arms)
    (heads : HeadReady Φ Γ c t σ τ arms) : OrderedArms Φ Γ c t σ τ k arms := by
  exact scan.orderedWithin fun h => heads h.2

/-- The recorded narrowing does not introduce a constructor table or
a tuple layout. Pattern dispatch is otherwise independent of this type. -/
theorem narrowPattern {p : Pattern} {n : Nat} {v : Open Φ σ}
    (origin : t = input ∨ (Check.narrowsToNat input .nat = true ∧ t = .nat)) :
    matchPat .testing n c p t σ v = matchPat .testing n c p input σ v ∧
    BodyLimits.pattern c false n t p = BodyLimits.pattern c false n input p := by
  rcases origin with rfl | ⟨narrows,rfl⟩
  · exact ⟨rfl,rfl⟩
  cases input <;> try contradiction
  all_goals
    cases n with
    | zero => exact ⟨rfl,by rw [BodyLimits.pattern.eq_def,BodyLimits.pattern.eq_def]⟩
    | succ n =>
      obtain ⟨kind,sp⟩ := p
      constructor
      · rw [matchPat.eq_def,matchPat.eq_def]
        cases kind <;> rfl
      · rw [BodyLimits.pattern.eq_def,BodyLimits.pattern.eq_def]
        cases kind <;> rfl

/-- Which scope can be used for a checked body. In particular the
ordered matcher never hands the body an arbitrary pattern result. -/
inductive ArmContext (c : Cx) (t : Check.Ty) (σ : Ty) (arms : List Arm)
    (original : Pattern) (e : SExpr) (n : Nat) : Cx → Prop where
  | ordered {p} {Φ : FnTyEnv} {r : PRes Φ} (choice : Alternative original p)
      (test : matchPat .testing n c.deeper p t σ (fun _ => varAt (c.temp "ms") σ) = .ok r) :
      ArmContext c t σ arms original e n r.cx
  | flat {ctors ctor binds}
      (names : c.ctorInfo t = .ok ctors) (inTable : ctor ∈ ctors)
      (picked : ctorArm ctor.1 (ctor.2.map c.patternField) n arms = .ok (binds,e)) :
      ArmContext c t σ arms original e n (binds.foldl (fun scope b => scope.bind b.2) c)

/-- A successful scan may inspect only a prefix of the constructors.
A completed refusal stops the flat scan before any later constructor.
The final selected constructor needs no sequential scan. -/
inductive FlatScan (c : Cx) (t : Check.Ty) (k : Nat) (arms : List Arm) :
    List Matching.Constructor → Prop where
  | empty (retry : QueueScan c t (k+1) arms) : FlatScan c t k arms []
  | refuse {name} {fs : List Check.Field} {rest msg}
      (failed : ctorArm name (fs.map c.patternField) k arms = .error msg)
      (done : msg ≠ exhausted) (retry : QueueScan c t (k+1) arms) :
      FlatScan c t k arms ((name,fs)::rest)
  | last {name} {fs : List Check.Field} {binds e j}
      (pick : ctorArm name (fs.map c.patternField) k arms = .ok (binds,e))
      (scan : BodyLimits.AtTypeScan j c k e) : FlatScan c t k arms [(name,fs)]
  | more {name} {fs : List Check.Field} {binds e j next rest}
      (pick : ctorArm name (fs.map c.patternField) k arms = .ok (binds,e))
      (scan : BodyLimits.AtTypeScan j c k e)
      (tail : FlatScan c t k arms (next::rest)) :
      FlatScan c t k arms ((name,fs)::next::rest)

def ArmScan (c : Cx) (t : Check.Ty) (k : Nat) (arms : List Arm) : Prop :=
  match c.ctorInfo t with
  | .error _ => QueueScan c t (k+1) arms
  | .ok cs => if flatNames c t arms then FlatScan c t k arms cs else QueueScan c t (k+1) arms

inductive Payloads (c : Cx) : List Matching.Constructor → List Ty → Prop where
  | nil : Payloads c [] []
  | cons {name : String} {fs : List Check.Field} {ts cs pts}
      (fields : fs.mapM (c.lay ·.ty) = .ok ts) (tail : Payloads c cs pts) :
      Payloads c ((name,fs)::cs) (Front.tupTy ts::pts)

variable {ctors : List Matching.Constructor} {pts : List Ty}
open Front (lay layDepth layCtors layAll)

theorem Payloads.aligned (h : Payloads c ctors pts) :
    ctors.length = pts.length ∧ Matching.sum (ctors.zip pts) = Front.sumTy pts := by
  have eq : (ctors.zip pts).map Prod.snd = pts := by
    induction h with
    | nil => rfl
    | cons _ _ ih => exact congrArg (_ :: ·) ih
  refine ⟨?_,by rw [Matching.sum,eq]⟩
  clear eq
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem fieldMap {fs : List Check.Field} {ts}
    (h : (fs.map (·.ty)).mapM c.lay = .ok ts) : fs.mapM (c.lay ·.ty) = .ok ts := by
  rw [List.mapM_map] at h
  exact h

private theorem variantLayouts {n} {cs : List Check.Ctor}
    (le : n ≤ layDepth) (h : layCtors c.st n cs = some pts) :
    Payloads c (cs.map fun k => (k.name,k.fields)) pts ∧
    ((cs.map fun k => k.fields.map (·.ty)).mapM fun fs => do
      return Front.payloadTy (← fs.mapM c.lay)) = .ok pts := by
  induction cs generalizing n pts with
  | nil =>
    cases n <;> rw [layCtors] at h
    · contradiction
    cases h; exact ⟨.nil,rfl⟩
  | cons k cs ih =>
    cases n with
    | zero => rw [layCtors] at h; contradiction
    | succ n =>
      rw [layCtors] at h
      cases hd : layAll c.st n (k.fields.map (·.ty)) with
      | none => rw [hd] at h; contradiction
      | some ts =>
        rw [hd] at h
        cases tl : layCtors c.st n cs with
        | none => rw [tl] at h; contradiction
        | some us =>
          rw [tl] at h
          cases h
          have mapped := fieldLayouts (c := c) (Nat.le_of_succ_le le) hd
          obtain ⟨tail,read⟩ := ih (by omega) tl
          refine ⟨?_,?_⟩
          · rw [show Front.payloadTy ts = Front.tupTy ts by cases ts <;> rfl]
            exact .cons (fieldMap mapped) tail
          · rw [List.map_cons,List.mapM_cons,mapped,read]; rfl

theorem matchPayloads (names : c.ctorInfo t = .ok ctors)
    (visible : ∀ i, t = .def_ i → c.st.opaqueTys.contains i = false)
    (layout : lay c.st layDepth t = some σ) :
    ∃ pts, c.payloadTys t = .ok pts ∧ Payloads c ctors pts ∧ σ = Matching.sum (ctors.zip pts) := by
  rw [show layDepth = (layDepth-1)+1 from rfl] at layout
  cases t <;> simp only [Cx.ctorInfo] at names <;> try contradiction
  case option t =>
    cases names
    rw [lay] at layout
    cases hit : lay c.st (layDepth-1) t with
    | none => rw [hit] at layout; contradiction
    | some s =>
      rw [hit] at layout
      cases layout
      have get : c.lay t = .ok s := by
        unfold Cx.lay; rw [layoutMore (Nat.sub_le ..) hit]; rfl
      refine ⟨[.bool,s],?_,.cons (ts := []) rfl (.cons (ts := [s]) ?_ .nil),rfl⟩
      · simp only [Cx.payloadTys,Cx.ctors,Bind.bind,Except.bind,Pure.pure,Except.pure,
          List.mapM_cons,List.mapM_nil,get]
        rfl
      · rw [List.mapM_cons]; simp only [get]; rfl
  case def_ id =>
    split at names <;> try contradiction
    rename_i name cs slot
    cases names
    rw [lay] at layout
    simp only [visible id rfl,Bool.false_eq_true,↓reduceIte,slot,Bind.bind,Option.bind,
      Pure.pure] at layout
    cases hs : layCtors c.st (layDepth-1) cs with
    | none => rw [hs] at layout; contradiction
    | some ts =>
      rw [hs] at layout
      cases layout
      obtain ⟨table,read⟩ := variantLayouts (Nat.sub_le ..) hs
      refine ⟨ts,?_,table,table.aligned.2.symm⟩
      simp only [Cx.payloadTys,Cx.ctors,slot,Bind.bind,Except.bind,Pure.pure,Except.pure]
      exact read

/-- Matching puts each later constructor under a fresh sum variable.
Only slots of earlier sum eliminators may be shadowed. -/
inductive ChainEnv (Γ : TyEnv) : TyEnv → Prop where
  | root : ChainEnv Γ Γ
  | next {Δ ty} : ChainEnv Γ Δ → ChainEnv Γ (Δ.extend (generated "m") ty)

def FlatReady (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty) (k : Nat)
    (arms : List Arm) (ctors : List Matching.Constructor) : Prop :=
  ∀ {Δ ctor ts binds e j}, ChainEnv Γ Δ → ctor ∈ ctors →
    ctor.2.mapM (c.lay ·.ty) = .ok ts →
    ctorArm ctor.1 (ctor.2.map c.patternField) k arms = .ok (binds,e) →
    BodyLimits.AtTypeScan j c k e →
    Matching.Branch Φ c τ k arms Δ ctor (Front.tupTy ts)

private def runFlat (Φ : FnTyEnv) (c : Cx) (τ : Ty) (k : Nat) (arms : List Arm)
    (Δ : TyEnv) (ctor : Matching.Constructor) (p : Ty) :
    E ((x : Var) × Tm Φ (Δ.extend x p) τ) := do
  let (binds,e) ← ctorArm ctor.1 (ctor.2.map c.patternField) k arms
  let ts ← ctor.2.mapM (c.lay ·.ty)
  let x := if binds.isEmpty then generated "ignore" else generated "p"
  let (ls,scope) := fieldLets (Φ := Φ) c ts x binds
  let b ← wrapLets ls (Δ.extend x p) fun env => trAt k Φ env scope τ e
  return ⟨x,b⟩

private theorem flatBranch {ctor pt}
    (h : Matching.Branch Φ c τ k arms Γ ctor pt) :
    ∃ b, runFlat Φ c τ k arms Γ ctor pt = .ok b := by
  obtain ⟨binds,e,ts,pick,fields,_,body⟩ := h
  simp only [runFlat,pick,fields,Bind.bind,Except.bind,body.sound]
  exact ⟨_,rfl⟩

/-- A refusal after earlier successes must be propagated through those
successes. No translation or budget is requested for the remaining cases. -/
theorem FlatScan.chain {all : List Matching.Constructor} {Δ : TyEnv}
    (scan : FlatScan c t k arms ctors) (table : Payloads c ctors pts)
    (inside : ∀ ctor ∈ ctors, ctor ∈ all) (env : ChainEnv Γ Δ)
    (ready : FlatReady Φ Γ c τ k arms all) (term : Tm Φ Δ (Matching.sum (ctors.zip pts))) :
    Matching.Covered Φ c τ k arms Δ (ctors.zip pts) ∨
      (QueueScan c t (k+1) arms ∧ ∃ msg, msg ≠ exhausted ∧
        matchChain (generated "m") (runFlat Φ c τ k arms) Δ (ctors.zip pts) term = .error msg) := by
  induction scan generalizing pts Δ with
  | empty retry =>
    cases table
    exact .inr ⟨retry,"translator: a match on a type without constructors",by decide,by simp only [List.zip_nil_left,matchChain]; rfl⟩
  | @refuse name fs rest msg failed done retry =>
    cases table with
    | cons fields tail =>
      refine .inr ⟨retry,msg,done,?_⟩
      cases tail <;> simp only [List.zip_cons_cons,List.zip_nil_left,matchChain,
        runFlat,failed,Bind.bind,Except.bind] <;> rfl
  | last pick scan =>
    cases table with
    | cons fields tail =>
      cases tail
      exact .inl (.last (ready env (inside _ List.mem_cons_self) fields pick scan))
  | @more name fs binds e j next rest pick scan tail ih =>
    cases table with
    | @cons _ _ ts _ us fields more =>
      have first := ready env (inside _ List.mem_cons_self) fields pick scan
      let ty := Matching.sum ((next::rest).zip us)
      let x := generated "m"
      have get : Δ.extend x ty x = some ty := by simp [TyEnv.extend]
      obtain ⟨v,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) get
      rcases ih more (fun ctor mem => inside ctor (.tail _ mem)) (.next env) v with
        covered | ⟨retry,msg,done,fail⟩
      · cases more
        exact .inl (.more first covered)
      obtain ⟨⟨_,_⟩,run⟩ := flatBranch first
      refine .inr ⟨retry,msg,done,?_⟩
      cases more
      simp only [List.zip_cons_cons,matchChain,run,Bind.bind,Except.bind]
      simp only [x,ty,Matching.sum,List.zip_cons_cons] at read fail
      simp only [read,fail]

/-- Dispatch on the shared table. Re-enter the ordered matcher only
when the name check declines or a scanned flat probe has finished. -/
theorem ArmScan.plan (h : ArmScan c t k arms)
    (visible : ∀ i, t = .def_ i → c.st.opaqueTys.contains i = false)
    (layout : lay c.st layDepth t = some σ)
    (ordered : QueueScan c t (k+1) arms → OrderedArms Φ Γ c t σ τ (k+1) arms)
    (flat : ∀ cs, c.ctorInfo t = .ok cs → flatNames c t arms = true →
      FlatReady Φ Γ c τ k arms cs) (term : Tm Φ Γ σ) : ArmPlan Φ Γ c t τ k arms term := by
  unfold ArmScan at h
  cases names : c.ctorInfo t with
  | error msg =>
    rw [names] at h
    exact .ordered names (ordered h)
  | ok cs =>
    obtain ⟨pts,read,table,rfl⟩ := matchPayloads names visible layout
    have len := table.aligned.1
    cases known : flatNames c t arms with
    | false =>
      simp only [names,known,Bool.false_eq_true,↓reduceIte] at h
      exact .retry names read len (.inl known) (ordered h)
    | true =>
      simp only [names,known,↓reduceIte] at h
      rcases h.chain table (fun _ mem => mem) .root (flat cs names known) term with
        covered | ⟨retry,msg,done,fail⟩
      · exact .flat names read len known covered
      refine .retry names read len (.inr ⟨msg,done,?_⟩) (ordered retry)
      rw [trArms,known]
      exact fail

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
