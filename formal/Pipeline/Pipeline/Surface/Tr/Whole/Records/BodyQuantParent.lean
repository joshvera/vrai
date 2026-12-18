import Pipeline.Surface.Tr.Whole.Records.BodyQuantLiterals
import Pipeline.Surface.Tr.Whole.Records.BodyQuantLookup
import Pipeline.Surface.Tr.Whole.Records.BodyQuantActions
import Pipeline.Surface.Tr.Whole.Records.BodyQuantKeys
import Pipeline.Surface.Tr.Whole.Records.BodyStmtTuple
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutRecorded

/-! F0019, #440. Derive binder transitions from the parent visit,
the domain scan and the ordered checker writes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyStmt (TupleTargets Separate)
open BodyHistory (bindRun)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c cx : Cx} {d n k : Nat} {sp pos : Span}
  {s b m z st : St} {rs : BodyLimits.RequestRoots st} {t : Check.Ty} {τ : Ty}
  {ps : List _root_.Surface.Pattern} {p : _root_.Surface.Pattern}
  {dom : _root_.Surface.Domain} {acc result : History}

/-- An alias at the tuple slot is followed by another alias for the
same slot. Removing the older copy commutes with all later writes,
even a component spelled "(tuple)". -/
private theorem aliasLookup (ws : List (BindingWrite Φ)) (ls : List (String × Var))
    (x : Var) (y : String) :
    let add := fun (a : List (String × Var)) (w : BindingWrite Φ) => w.localEntry :: a
    let pair := ("(tuple)",x)
    (ws.foldl add (pair :: pair :: ls)).lookup y = (ws.foldl add (pair :: ls)).lookup y := by
  have keep (a b : List (String × Var)) (eq : a.lookup y = b.lookup y) :
      (ws.foldl (fun l w => w.localEntry :: l) a).lookup y =
      (ws.foldl (fun l w => w.localEntry :: l) b).lookup y := by
    induction ws generalizing a b with
    | nil => exact eq
    | cons w ws ih =>
      apply ih
      change (w.localEntry :: a).lookup y = (w.localEntry :: b).lookup y
      cases w.localEntry <;> simp only [List.lookup_cons,eq]
  apply keep
  simp only [List.lookup_cons]
  split <;> rfl

private theorem firstAlias {x : Var} {ws : List (BindingWrite Φ)}
    (run : bindingWrites n c (some x) (.mk (.tuple ps) sp) t τ (fun _ => varAt x τ) = .ok ws) :
    ∃ rest, ws = .alias .tuple x :: rest := by
  cases n with
  | zero => rw [bindingWrites] at run; contradiction
  | succ n =>
    rw [bindingWrites.eq_def] at run
    simp only [Bind.bind,Except.bind,pure,Except.pure] at run
    repeat' first | contradiction | split at run
    cases run
    exact ⟨_,rfl⟩

private theorem binderSafe (c : Cx) : BodyStmt.TupleLet.Safe c.deeper (c.temp "b") := by
  refine ⟨fun y => Cx.temp_ne_name _ _ _ y,?_⟩
  intro j eq
  have h := congrArg (fun v : String => v.toList[1]?) eq
  simp only [Cx.temp,BodyStmt.slot,generated,String.toList_append] at h
  cases h

/-- The binder loop pushes "(tuple)" before letPatternAt pushes it
again. Use the statement induction for all nested projections. They
read the original scrutinee, even when a later tuple hides the slot. -/
theorem tupleBinding {a : Cx} (frame : BodyStmt.Frame b Γ c)
    (sep : Separate c) (slots : TupleTargets c) (free : c.temp "b" ∉ c.live)
    (write : (Check.bind "(tuple)" t).run b = .ok ((),m))
    (run : (Check.letPatternAt d (.mk (.tuple ps) sp) t .none).run m = .ok ((),z))
    (layout : Front.lay c.st Front.layDepth t = some τ)
    (scan : BodyLimits.pattern a true k t (.mk (.tuple ps) sp) = .ok ()) (le : k ≤ n) :
    SeparatedBinding n Φ Γ c (.mk (.tuple ps) sp) t τ z := by
  let x := c.temp "b"
  let Δ := Γ.extend x τ
  have safe := binderSafe c
  have keep : BodyStmt.Preserves c Γ Δ := by
    intro y mem
    have ne : y ≠ x := fun eq => free (by rw [eq] at mem; exact mem)
    simp [Δ,TyEnv.extend,ne]
  have prior := frame.preserve keep
  have input : BodyStmt.TupleLet.Input c.deeper x τ b Δ c.locals :=
    ⟨⟨prior.unit,prior.owner,prior.active,prior.recording,prior.scope.receiver,prior.scope.visible⟩,
      sep,slots,by simp [Δ,TyEnv.extend]⟩
  cases write
  have first := BodyStmt.TupleLet.aliasSlot (Φ := Φ) (c := c.deeper)
    (origin := .tuple) layout safe input
  obtain ⟨ws,ok,valid⟩ := BodyStmt.TupleLet.checked d run
    (BodyStmt.TupleLet.reflexive t) (c := c.deeper) layout safe
    (root := some x) (.inr ⟨rfl,rfl⟩) (BodyStmt.Guard.variableRead (Φ := Φ)) scan le
  obtain ⟨rest,rfl⟩ := firstAlias ok
  obtain ⟨ready,post⟩ := valid first.2
  let add := fun (l : List (String × Var)) (w : BindingWrite Φ) => w.localEntry :: l
  let next := { c.deeper with locals := rest.foldl add (("(tuple)",x) :: c.locals) }
  let ls := rest.filterMap BindingWrite.toLet
  have bind : bindPat (Φ := Φ) n c (.mk (.tuple ps) sp) t τ = .ok (x,ls,next) := by
    unfold x at ok
    simp only [bindPat,matchBinding,ok,Bind.bind,Except.bind,pure,Except.pure]
    rfl
  have scope : BodyStmt.Frame z (BodyStmt.letEnv ls Δ) next := by
    refine ⟨post.frame.unit,post.frame.owner,post.frame.active,post.frame.recording,
      post.frame.scope.receiver,?_⟩
    intro y u info seen
    obtain ⟨v,σ,lookup,lay,hit⟩ := post.frame.scope.visible y u info seen
    refine ⟨v,σ,?_,lay,hit⟩
    have eq := aliasLookup rest c.locals x y
    change (rest.foldl add (("(tuple)",x) :: ("(tuple)",x) :: c.locals)).lookup y = _ at eq
    change (next.locals.lookup y = some v ∨
      next.locals.lookup y = none ∧ y = "self" ∧ next.self = some v)
    unfold next
    dsimp only
    rw [← eq]
    exact lookup
  refine ⟨⟨x,ls,next,bind,ready,scope,rfl,rfl,rfl⟩,?_⟩
  intro y lets q eq
  rw [bind] at eq
  cases eq
  refine ⟨post.separate.1,?_⟩
  intro y w mem
  apply post.separate.2 y w
  have lift (ws : List (BindingWrite Φ)) (a b : List (String × Var)) (sub : a ⊆ b) :
      ws.foldl add a ⊆ ws.foldl add b := by
    induction ws generalizing a b with
    | nil => exact sub
    | cons hd tl ih => exact ih _ _ (List.cons_subset_cons _ sub)
  exact lift rest _ _ (List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))) mem

/-- Successful singleton checks have exactly two shapes. In particular
the outer tuple slot precedes the ordinary let-pattern traversal. -/
inductive BinderWrite (d : Nat) (t : Check.Ty) (m z : St) : _root_.Surface.Pattern → Prop where
  | name {x : _root_.Surface.Ident} {path sp}
      (write : (Check.bind x.text t).run m = .ok ((),z)) :
      BinderWrite d t m z (.mk (.path ⟨[x],path⟩) sp)
  | tuple {u ps sp}
      (write : (Check.bind "(tuple)" t).run m = .ok ((),u))
      (parts : (Check.letPatternAt d (.mk (.tuple ps) sp) t .none).run u = .ok ((),z)) :
      BinderWrite d t m z (.mk (.tuple ps) sp)

set_option maxHeartbeats 1200000 in
theorem binderWrite
    (head : (bindersFrom d false acc [.mk p dom pos]).run s = .ok (result,z)) :
    ∃ t b m, (checkDomain d dom).run s = .ok (t,b) ∧
      (Check.notePat p.sp t).run b = .ok ((),m) ∧ BinderWrite d t m z p := by
  cases dom <;>
    simp only [bindersFrom,List.forIn_cons,List.forIn_nil,bind_assoc] at head
  all_goals
    obtain ⟨t,b,domain,rest⟩ := bindRun head
    obtain ⟨⟨⟩,m,note,rest⟩ := bindRun rest
    refine ⟨t,b,m,domain,note,?_⟩
  case' in_ e _ =>
    cases blocked : (Check.namesIn e).any acc.2.contains
    case true =>
      simp only [blocked,↓reduceIte,bind_assoc] at rest
      obtain ⟨_,_,bad,_⟩ := bindRun rest
      contradiction
    simp only [blocked,Bool.false_eq_true,↓reduceIte] at rest
  all_goals
    obtain ⟨kind,site⟩ := p
    cases kind <;> simp only [bind_assoc,pure_bind] at rest
    all_goals try solve | obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction
    case path =>
      rename_i q _
      obtain ⟨xs,path⟩ := q
      match xs with
      | [x] =>
        simp only [List.length_cons,List.length_nil,beq_self_eq_true,↓reduceIte,
          bind_assoc,pure_bind,show Check.pathText ⟨[x],path⟩ = x.text by simp [Check.pathText]] at rest
        obtain ⟨_,_,write,done⟩ := bindRun rest
        cases done
        exact .name write
      | [] | _ :: _ :: _ =>
        simp at rest
        contradiction
    case tuple =>
      obtain ⟨_,u,write,rest⟩ := bindRun rest
      obtain ⟨_,_,parts,done⟩ := bindRun rest
      cases done
      exact .tuple write parts

private theorem bindCaller {x : Var} {ls : List (PLet Φ)}
    (ok : bindPat n c p t τ = .ok (x,ls,cx)) : BodyStmt.caller cx = BodyStmt.caller c := by
  unfold bindPat at ok
  split at ok <;> try (cases ok; rfl)
  simp only [Bind.bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i r hit
  simp only [matchBinding,Bind.bind,Except.bind,pure,Except.pure] at hit
  split at hit <;> try contradiction
  cases hit
  cases ok
  rfl

private theorem bindUnit {x : Var} {ls : List (PLet Φ)}
    (ok : bindPat n c p t τ = .ok (x,ls,cx)) : cx.unit = c.unit := by
  have unit := congrArg Cx.unit (bindCaller ok)
  exact unit

theorem QuantPrefix.unit {bs whole budget} {Δ : TyEnv}
    (path : QuantPrefix Φ Γ cx whole budget n Δ c bs) : c.unit = cx.unit := by
  induction path with
  | start => rfl
  | step _ _ bind _ ih =>
    rw [bindUnit bind,← ih]
    unfold Cx.quantScope
    split <;> rfl

private theorem valueDomainRun {e : SExpr} {w : Option Check.Ty}
    (run : (Check.valueDomainAt d e w false).run s = .ok (t,b)) :
    ∃ i v, d = i+1 ∧ (Check.exprAt i e (w.map .set)).run s = .ok (v,b) ∧
      v.ty = .set t := by
  cases d with
  | zero => rw [Check.valueDomainAt.eq_def] at run; contradiction
  | succ i =>
    rw [Check.valueDomainAt.eq_def] at run
    obtain ⟨v,u,child,rest⟩ := bindRun run
    cases eq : v.ty <;> simp only [eq,Bool.false_eq_true,↓reduceIte] at rest
    all_goals try solve | obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    cases rest
    exact ⟨_,_,rfl,child,eq⟩

theorem domainValue {e : SExpr}
    (run : (checkDomain d (.in_ e)).run s = .ok (t,b)) :
    ∃ i v, d = i+1 ∧ (Check.exprAt i e none).run s = .ok (v,b) ∧ v.ty = .set t :=
  valueDomainRun (w := none) run

/-- A map with a single key forwards the expected key type through
domainWantAt and valueDomainAt before the expression check. -/
theorem mapDomainValue {e : SExpr} {w : Option Check.Ty}
    (run : (Check.domainWantAt d (.in_ e) w).run s = .ok (t,b)) :
    ∃ i v, d = i+2 ∧ (Check.exprAt i e (w.map .set)).run s = .ok (v,b) ∧
      v.ty = .set t := by
  cases d with
  | zero => rw [Check.domainWantAt.eq_def] at run; contradiction
  | succ j =>
    rw [Check.domainWantAt.eq_def] at run
    obtain ⟨i,v,rfl,expr,ty⟩ := valueDomainRun (w := w) (d := j) (e := e) run
    exact ⟨i,v,rfl,expr,ty⟩

private theorem frameAfterDomain (frame : BodyStmt.Frame s Γ c)
    (preserved : BodyExpr.Preserves s b) : BodyStmt.Frame b Γ c := by
  obtain ⟨body,unit,owner,record,_⟩ := preserved
  refine ⟨unit.trans frame.unit,owner.trans frame.owner,frame.active,
    record.trans frame.recording,?_⟩
  constructor
  · rw [body]; exact frame.scope.receiver
  · rw [body]; exact frame.scope.visible

/-- A domain check can populate caches and recordings. Its lexical
body and caller fields are the ones needed for the next pattern. -/
theorem domainWantFrame {w : Option Check.Ty}
    (frame : BodyStmt.Frame s Γ c)
    (run : (Check.domainWantAt d dom w).run s = .ok (t,b)) :
    BodyStmt.Frame b Γ c := by
  obtain ⟨body,owner⟩ := ((BodyExpr.Lexical.step d).domainWantAt dom w).run run
  have eff := ((BodyHistory.Pass.step d).domainWantAt dom w).run (b := true) run
  exact frameAfterDomain frame ⟨body,eff.cur,owner,eff.record,eff.staticOnly⟩

theorem checkDomainFrame (frame : BodyStmt.Frame s Γ c)
    (run : (checkDomain d dom).run s = .ok (t,b)) :
    BodyStmt.Frame b Γ c := by
  cases dom with
  | type te => exact domainWantFrame (dom := .type te) (w := none) frame run
  | in_ e =>
    obtain ⟨_,_,_,expr,_⟩ := domainValue run
    exact frameAfterDomain frame (BodyExpr.exprPreserves expr)

private theorem afterNote (frame : BodyStmt.Frame b Γ c)
    (note : (Check.notePat sp t).run b = .ok ((),m)) : BodyStmt.Frame m Γ c := by
  unfold Check.notePat at note
  simp only [StateT.run_bind,StateT.run_get,pure_bind,frame.recording,Bool.not_true,
    Bool.false_eq_true,↓reduceIte,frame.owner] at note
  split at note <;> cases note <;> exact
    ⟨frame.unit,rfl,frame.active,rfl,frame.scope.receiver,frame.scope.visible⟩

private theorem tupleSeparate (c : Cx) :
    Separate (c.quantScope (.mk (.tuple ps) sp)) := by
  constructor
  · intro x eq
    apply c.freshScope_avoids c.fn x
    change c.self = some (c.freshScope c.fn ++ "." ++ x) at eq
    simp [Cx.live,eq]
  · intro y x mem
    apply False.elim
    apply c.freshScope_avoids c.fn x
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩))

variable {whole : List SBinder} {budget l : Nat} {block : _root_.Surface.Block}

/-- As in trBound, keep the recording owner and unit of the saved
expression, but clear the caller's locals and receiver. -/
def endpointCx (c : Cx) (key : String) (u : Nat) : Cx :=
  { c with unit := u, key := c.st.boundOwner key, locals := [], self := none }

open BodyHistory BodyHistory.Pass in
private theorem drainRecord {xs : List Visit}
    (run : (queue n).run s = .ok (xs,z))
    (writes : ∀ v ∈ xs, Effect true v.before v.after) :
    z.record = s.record :=
  (drain (xs := []) (P := fun a _ => a.record = s.record)
    (Q := fun v => Effect true v.before v.after)
    (fun _ on step => step.record.trans on) run rfl writes).2

open BodyHistory BodyHistory.Pass in
private theorem finalRecord {g : Graph} {model : String}
    (hc : Check.checkModel g model true = .ok st) : st.record = true := by
  obtain ⟨w⟩ := checkedHistory hc
  obtain ⟨p⟩ := phases w
  have writes := Pass.completed w
  rw [p.visits] at writes
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp writes
  have start : p.declared.record = true := by
    have eq := (setupRun p.setup).2.1
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at eq
    exact congrArg Prod.fst eq
  have finish : Effect true p.drained w.final :=
    (show Pass.Safe Check.markRecursion by unfold Check.markRecursion; checker_effect).run p.finish
  have last := congrArg St.record w.output
  calc
    st.record = w.final.record := last
    _ = p.drained.record := finish.record
    _ = p.lowered.record := drainRecord p.second late
    _ = p.defined.record := (Pass.model p).record
    _ = p.beforeEarly.record := drainRecord p.first (List.forall_mem_append.mp pre).2
    _ = p.declared.record := (direct p.calls).effect.record
    _ = true := start

/-- Retain the expression check that produced the saved payload. An
exclusive literal can be folded, and reusing the key at a later site
does not give that site ownership of the recorded span. -/
structure EndpointWrite (c : Cx) (key : String) (e : SExpr) (u : Nat) (adjust : Bool) where
  hit : c.st.boundExprs.get? key = some (e,u,adjust)
  original : SExpr
  exclusive : Bool
  payload : BodyLayout.PayloadOf original exclusive e adjust
  depth : Nat
  before : St
  stable : BodyHistory.Stable before c.st
  record : before.record = true
  unit : before.cur = u
  value : V
  after : St
  check : (Check.exprAt depth original (some .int)).run
    { before with body := Check.freshBody (.const false) } = .ok (value,after)
  saved : after.cur = u
  fresh : after.boundExprs.get? key = none
  name : String
  out : St
  bound : (Check.boundConstAt (depth+1) original exclusive).run before = .ok (key,out)
  write : Check.recordBound { after with body := before.body } (e,u,adjust) name = .ok (key,out)
  owner : c.st.boundNames.get? key = some (after.boundInfo name)

theorem endpointWrite {g : Graph} {model key : String} {e : SExpr} {u : Nat} {adjust : Bool}
    (hc : Check.checkModel g model true = .ok c.st)
    (hit : c.st.boundExprs.get? key = some (e,u,adjust)) :
    Nonempty (EndpointWrite c key e u adjust) := by
  obtain ⟨i,x,dec,b,v,a,post,name,out,stable,flags,bound,run,rfl,unit,saved,_,payload,fresh,write,owner⟩ :=
    BodyLayout.endpointSource hc hit
  have on : b.record = true := (congrArg Prod.fst flags).symm.trans (finalRecord hc)
  exact ⟨⟨hit,x,dec,payload,i,b,stable,on,unit,v,a,run,saved,fresh,name,out,bound,write,owner⟩⟩

private theorem payloadSpan {a b : SExpr} {i j} (payload : BodyLayout.PayloadOf a i b j) :
    a.sp = b.sp := by cases payload <;> rfl

/-- The expected integer layout rules out a width on the outer span
provided that this write survives. A coercion remains a separate read. -/
theorem EndpointWrite.plain {key : String} {e : SExpr} {u : Nat} {adjust : Bool}
    (visit : EndpointWrite c key e u adjust)
    (literal : Check.untypedLiteral e = true)
    (plain : (endpointCx c key u).wantAtRec u e.sp = none)
    (keep : BodyStmt.TypeWrite.Survives (endpointCx c key u) visit.after e.sp) :
    PlainEndpoint (endpointCx c key u) e := by
  refine ⟨literal,plain,?_⟩
  have span : visit.original.sp = e.sp := payloadSpan visit.payload
  rw [← span] at keep ⊢
  obtain ⟨t,read,compat,_⟩ := BodyStmt.TypeWrite.agreement visit.check visit.record keep
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr visit.check
  have int : Front.lay (endpointCx c key u).st Front.layDepth t = some .int :=
    (BodyExpr.compatibleLayout compat).trans trace.intLayout
  simp only [bvAt,read,Bind.bind,Option.bind,int]

/-- Plain literals need no child translation. A computed endpoint,
coercion or fixed-width read retains its actual visit obligation. -/
def EndpointInput (l n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (base c : Cx) (key : String) : Prop :=
  ∀ e u adjust, c.st.boundExprs.get? key = some (e,u,adjust) →
    domainWalk l (boundScope base key u) (n-4) e = .ok () →
    ¬ PlainEndpoint (endpointCx c key u) e →
    ∃ v, trAt (n-3) Φ Γ (endpointCx c key u) .int e = .ok v

/-- Match the single stored payload before using its surviving
record. No hypothesis is needed for other possible writer states. -/
theorem EndpointWrite.input {key : String} {e : SExpr} {u : Nat} {adjust : Bool}
    (visit : EndpointWrite c key e u adjust)
    (literal : Check.untypedLiteral e = true)
    (plain : (endpointCx c key u).wantAtRec u e.sp = none)
    (keep : BodyStmt.TypeWrite.Survives (endpointCx c key u) visit.after e.sp) :
    EndpointInput l n Φ Γ cx c key := by
  intro f j flag found _ other
  cases Option.some.inj (found.symm.trans visit.hit)
  exact False.elim (other (visit.plain literal plain keep))

private theorem computedPayload {a b : SExpr} {i j} (payload : BodyLayout.PayloadOf a i b j)
    (computed : ∀ x sp, b ≠ .mk (.int x) sp) : a = b := by
  cases payload with
  | same => rfl
  | fold => exact False.elim (computed _ _ rfl)

/-- A computed expression is checked before the key is saved. Use
that very check and the scan at the caller's remaining allowance.
The child supplies a value at the checked layout. The parent pays
for the integer conversion. -/
theorem EndpointWrite.computed {key : String} {e : SExpr} {u : Nat} {adjust : Bool}
    (visit : EndpointWrite c key e u adjust) (state : c.st = cx.st)
    (other : ∀ x sp, e ≠ .mk (.int x) sp)
    (child : (Check.exprAt visit.depth e (some .int)).run
        { visit.before with body := Check.freshBody (.const false) } =
          .ok (visit.value,visit.after) →
      domainWalk l (boundScope cx key u) (n-4) e = .ok () →
      ∀ σ, Front.lay c.st Front.layDepth visit.value.ty = some σ →
        ∃ v, tr (n-4) Φ Γ (endpointCx c key u) e = .ok ⟨σ,v⟩) :
    EndpointInput l n Φ Γ cx c key := by
  intro f j flag found paid _
  cases Option.some.inj (found.symm.trans visit.hit)
  have check := visit.check
  rw [computedPayload visit.payload other] at check
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr check
  obtain ⟨v,value⟩ := child check paid .int trace.intLayout
  have seen : EndpointVisit l (n-4) cx key :=
    ⟨e,u,adjust,by rw [← state]; exact visit.hit,paid⟩
  have room := seen.room
  rw [show n-3 = n-4+1 by omega]
  exact ⟨v,BodyExpr.intAt value⟩

theorem EndpointInput.term {key : String} {e : SExpr} {u : Nat} {adjust : Bool}
    (other : EndpointInput l (k+5) Φ Γ cx c key)
    (hit : c.st.boundExprs.get? key = some (e,u,adjust))
    (paid : domainWalk l (boundScope cx key u) (k+1) e = .ok ()) :
    ∃ v, trAt (k+2) Φ Γ (endpointCx c key u) .int e = .ok v := by
  by_cases literal : PlainEndpoint (endpointCx c key u) e
  · exact literal.term
  · exact other e u adjust hit paid literal

/-- Bool has no children. Ranges leave only non-plain endpoints.
Sets and maps descend at the residual allowance. Other types receive
the count and visits of any nested ranges from the same scan. -/
def TypedInputs (l n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (base c : Cx)
    (t : Check.Ty) (σ : Ty) : Prop :=
  match t with
  | .bool => True
  | .range lo hi => EndpointInput l n Φ Γ base c lo ∧ EndpointInput l n Φ Γ base c hi
  | .set u => ∀ τ, σ = .set τ → TypedInputs l (n-2) Φ Γ base c u τ
  | .map u v => ∀ κ ν, σ = .map κ ν →
      TypedInputs l (n-2) Φ Γ base c u κ ∧ TypedInputs l (n-2) Φ Γ base c v ν ∧
      TypedInputs l (n-2) Φ (Γ.extend (c.temp "keys") (.set κ)) base c.deeper v ν
  | _ => (∃ a : BodyLimits.ScanCx, a.toCx = base ∧ SizedVisits l n a t) →
      ∃ u, typeDom n Φ Γ c t = .ok ⟨.set σ,u⟩
termination_by structural t

/-- Domain translation is requested only for the checked operand.
Bool is supplied directly using the two domain dispatches paid by the scan. -/
def DomainIH (l d n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx c : Cx) (s b : St)
    (dom : _root_.Surface.Domain) (t : Check.Ty) : Prop :=
  ∀ σ, Front.lay c.st Front.layDepth t = some σ →
    match dom with
    | .in_ e => ∀ i v, d = i+1 → (Check.exprAt i e none).run s = .ok (v,b) →
        v.ty = .set t → BodyLimits.Scanned l cx n (.value e) →
        ∃ a, tr n Φ Γ c e = .ok ⟨.set σ,a⟩
    | .type _ => TypedInputs l n Φ Γ cx c t σ

def BinderInputs (l d n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx c target : Cx) (s m : St)
    (p : _root_.Surface.Pattern) (dom : _root_.Surface.Domain) : Prop :=
  ∀ t b u, (checkDomain d dom).run s = .ok (t,b) →
    (Check.notePat p.sp t).run b = .ok ((),u) → BinderWrite d t u m p →
    PatternHistory u c p.sp ∧ DomainIH l d n Φ Γ cx c s b dom t ∧
    (∀ ps sp, p = .mk (.tuple ps) sp → TupleTargets target ∧ target.temp "b" ∉ target.live)

/-- Both prefixes are required. A domain may depend on an earlier
binder. Its post-frame is the one that receives the pattern write. -/
def QuantChildren (rs : BodyLimits.RequestRoots st) (l d : Nat) (start : St)
    (whole : List SBinder) (budget : Nat) (Γ : TyEnv) (cx : Cx) (Φ : FnTyEnv) : Prop :=
  ∀ s m a r p dom pos rest n Δ c,
    LocalBinders rs d start whole budget Δ cx s a (.mk p dom pos :: rest) (n+1) Φ Δ c →
    QuantPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest) →
    (bindersFrom d false a [.mk p dom pos]).run s = .ok (r,m) →
    BinderInputs l d n Φ Δ cx c (c.quantScope p) s m p dom

variable {a : BodyLimits.ScanCx}

/-- Read the committed type in the scanner's context, before choosing
the domain translation. Prefix locals and temporaries do not affect it. -/
theorem BinderScan.recorded
    (site : BinderScan a (domainWalk l) (n+2) (.mk p dom pos))
    (same : a.toCx = cx) (state : c.st = cx.st) (home : c.unit = cx.unit) (key : c.key = cx.key)
    (initial : BodyStmt.Frame s Γ c) (checked : (checkDomain d dom).run s = .ok (t,b))
    (note : (Check.notePat p.sp t).run b = .ok ((),m)) (hist : PatternHistory m c p.sp) :
    cx.patTyRec cx.unit p.sp = some t := by
  have frame := afterNote (checkDomainFrame initial checked) note
  have read := (site.checked (state.trans (congrArg Cx.st same.symm))
    (home.trans (congrArg Cx.unit same.symm)) (key.trans (congrArg Cx.key same.symm))
    note frame.recording frame.unit frame.owner hist).1
  unfold Cx.patTyRec at read
  rw [state,home,key] at read
  exact read

/-- Use the two saved records independently. Only the upper flag
determines whether translation adjusts the end of the range. -/
theorem scannedRange {lo hi : String}
    (state : c.st = cx.st)
    (low : EndpointVisit l (n-4) cx lo) (high : EndpointVisit l (n-4) cx hi)
    (left : EndpointInput l n Φ Γ cx c lo) (right : EndpointInput l n Φ Γ cx c hi) :
    ∃ a, typeDom n Φ Γ c (.range lo hi) = .ok ⟨.set .int,a⟩ := by
  have room := low.room
  obtain ⟨k,rfl⟩ : ∃ k, n = k+5 := ⟨n-5,by omega⟩
  obtain ⟨e,u,δ,hit,paid⟩ := low
  obtain ⟨f,v,ε,found,visited⟩ := high
  rw [← state] at hit found
  exact rangeDomain (k := k+3)
    (recordedBound (k := k+2) hit (left.term hit paid))
    (recordedBound (k := k+2) found (right.term found visited))

/-- Siblings receive the same residual allowance. A map also
translates its value under the actual temporary for the key set. -/
theorem scannedTypeDomain {σ : Ty} {count : Nat}
    (size : BodyLimits.sizeOfDomain (domainWalk l) a pos n .typeDom t = .ok count)
    (same : a.toCx = cx) (state : c.st = a.st)
    (layout : Front.lay c.st Front.layDepth t = some σ)
    (other : TypedInputs l n Φ Γ cx c t σ) :
    ∃ u, typeDom n Φ Γ c t = .ok ⟨.set σ,u⟩ := by
  induction n using Nat.strongRecOn generalizing Γ c t σ count with
  | ind n ih =>
    match n with
    | 0 | 1 => contradiction
    | k+2 =>
      rw [TypedInputs.eq_def] at other
      split at other
      · change some Ty.bool = some σ at layout
        cases layout
        exact ⟨_,boolDomain⟩
      · change some Ty.int = some σ at layout
        cases layout
        obtain ⟨low,high⟩ := rangeVisits size
        rw [same] at low high
        exact scannedRange (state.trans (congrArg Cx.st same)) low high other.1 other.2
      · rename_i u
        obtain ⟨τ,rfl,elem⟩ := setLayout layout
        change BodyLimits.sizeOfDomain (domainWalk l) a pos (k+1) .tyDom (.set u) = .ok count at size
        rw [BodyLimits.sizeOfDomain] at size
        obtain ⟨_,child,_⟩ := BodyLimits.splitRun size
        obtain ⟨_,term⟩ := ih k (by omega) child state elem (other τ rfl)
        rw [typeDom.eq_def]
        exact powersetDomain term
      · rename_i u v
        obtain ⟨κ,ν,rfl,key,val⟩ := mapLayout layout
        change BodyLimits.sizeOfDomain (domainWalk l) a pos (k+1) .tyDom (.map u v) = .ok count at size
        rw [BodyLimits.sizeOfDomain] at size
        obtain ⟨_,left,tail⟩ := BodyLimits.splitRun size
        obtain ⟨_,right,_⟩ := BodyLimits.splitRun tail
        obtain ⟨keys,values,under⟩ := other κ ν rfl
        rw [typeDom.eq_def]
        exact mapTypeDomain (ih k (by omega) left state key keys)
          (ih k (by omega) right state val values)
          (ih k (by omega) (c := c.deeper) right state val under)
      · exact other ⟨a,same,sizedVisits size⟩

private theorem typedChild {σ : Ty} {te : _root_.Surface.TypeExpr}
    (site : BinderScan a (domainWalk l) (n+2) (.mk p (.type te) pos))
    (same : a.toCx = cx)
    (state : c.st = a.st) (home : c.unit = a.unit) (key : c.key = a.key)
    (read : c.patTyRec c.unit p.sp = some t)
    (layout : Front.lay c.st Front.layDepth t = some σ)
    (other : TypedInputs l n Φ Γ cx c t σ) :
    ∃ a, typeDom n Φ Γ c t = .ok ⟨.set σ,a⟩ := by
  unfold Cx.patTyRec at read
  rw [state,home,key] at read
  obtain ⟨_,size⟩ := (site.2.2.2.2 te rfl).2 _ read
  exact scannedTypeDomain size same state layout other

/-- The scanner reads the fixed parent context. The child term must
use the current locals. Only the three components of the pattern key
and the final checker state cross that boundary. -/
theorem BinderScan.domain
    (site : BinderScan a (domainWalk l) (n+2) (.mk p dom pos))
    (same : a.toCx = cx) (state : c.st = a.st) (home : c.unit = a.unit) (key : c.key = a.key)
    (child : ∀ j e, domainWalk l a j e = .ok () → BodyLimits.Scanned l cx j (.value e))
    (checked : (checkDomain d dom).run s = .ok (t,b))
    (note : (Check.notePat p.sp t).run b = .ok ((),m))
    (frame : BodyStmt.Frame m Γ c) (hist : PatternHistory m c p.sp)
    (domain : DomainIH l d n Φ Γ cx c s b dom t) :
    ∃ σ, DomainChild n Φ Γ c p.sp dom t σ ∧ Front.lay c.st Front.layDepth t = some σ ∧
      (BodyLimits.simple p = none → BodyLimits.pattern a true (n+1) t p = .ok ()) := by
  obtain ⟨read,⟨σ,layout⟩,pattern⟩ := site.checked state home key note
    frame.recording frame.unit frame.owner hist
  refine ⟨σ,⟨read,?_⟩,layout,pattern⟩
  specialize domain σ layout
  cases dom with
  | in_ e =>
    obtain ⟨i,v,depth,expr,set⟩ := domainValue checked
    exact domain i v depth expr set (child n e (site.2.2.2.1 e rfl))
  | type te => exact typedChild site same state home key read layout domain

theorem scannedChildren
    (parent : cx.st = st) (scan : BooleanScan cx (budget+2) l whole block)
    (children : QuantChildren rs l d s whole budget Γ cx Φ) :
    BinderChildren rs d s whole budget Γ cx Φ := by
  intro start finish acc result p dom pos rest n Δ c here path head
  obtain ⟨t,b,u,checked,note,write⟩ := binderWrite head
  obtain ⟨hist,domain,slots⟩ := children _ _ _ _ _ _ _ _ _ _ _ here path head
    t b u checked note write
  have frame := afterNote (checkDomainFrame here.frame checked) note
  obtain ⟨a,done,same,entries,child⟩ := scan.entries
  obtain ⟨prior,eq,_,cost⟩ := here.prefixRun
  rw [eq] at entries
  have site := scanAtPrefix (mode := .set) (fuel := budget) rfl entries cost
  have state : c.st = a.st := here.sameState.trans (parent.symm.trans (congrArg Cx.st same.symm))
  have home : c.unit = a.unit := path.unit.trans (congrArg Cx.unit same.symm)
  have key : c.key = a.key := here.owner.trans (congrArg Cx.key same.symm)
  obtain ⟨σ,value,layout,pattern⟩ :=
    site.domain same state home key child checked note frame hist domain
  refine ⟨t,σ,value,?_⟩
  cases write with
  | name write => exact quantNameBinding frame write layout
  | @tuple u ps sp write parts =>
    obtain ⟨targets,free⟩ := slots ps sp rfl
    have scope : BodyStmt.Frame _ Δ (c.quantScope (.mk (.tuple ps) sp)) :=
      ⟨frame.unit,frame.owner,frame.active,frame.recording,frame.scope.receiver,frame.scope.visible⟩
    exact (tupleBinding (Φ := Φ) scope (tupleSeparate c) targets free write parts
      layout (pattern rfl) (Nat.le_refl _)).1

private theorem stmtCaller {step xs e}
    (path : BodyStmt.StmtPath rs e step d b xs n Γ cx) :
    cx.active = [cx.key] ∧ cx.recs = [] := by
  induction path with
  | root entry _ =>
    have req := entry.requested
    refine ⟨(BodySound.requestedContext req).2.2.2,?_⟩
    unfold BodyEntry.Requested at req
    split at req
    · rcases req with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · rfl
      · unfold Cx.bindState; split <;> rfl
    · rw [req.2]; unfold Cx.bindState; split <;> rfl
  | suffix _ _ move prior =>
    have kept := BodyStmt.moveCaller move
    exact ⟨(congrArg Cx.active kept).trans
      (prior.1.trans (congrArg (fun a => [a.key]) kept.symm)),
      (congrArg Cx.recs kept).trans prior.2⟩

private theorem stmtScope {step xs e}
    (path : BodyStmt.StmtPath rs e step d b xs n Γ cx) :
    cx.active = [cx.key] ∧ cx.recs = [] ∧ Separate cx ∧ TupleTargets cx ∧ BodyStmt.Spare cx :=
  ⟨(stmtCaller path).1,(stmtCaller path).2,path.separate,path.tupleTargets,path.spare⟩

private abbrev VisitScope (c : Cx) : Prop :=
  c.active = [c.key] ∧ c.recs = [] ∧ Separate c ∧ TupleTargets c ∧ BodyStmt.Spare c

private theorem VisitScope.deeper (h : VisitScope c) : VisitScope c.deeper :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.deeper⟩

private theorem VisitScope.bind (h : VisitScope c) (x : String) : VisitScope (c.bind x) :=
  ⟨h.1,h.2.1,h.2.2.1.bind x,h.2.2.2.1.bind x,h.2.2.2.2.bind x⟩

/-- Ordered match arms use testing patterns, with a different
scrutinee from a statement guard. Check payload scopes at the actual
recursive depth and thread the previous field's result into the next. -/
private theorem VisitScope.pattern (Φ : FnTyEnv) (n : Nat) :
    (∀ c p t σ v (r : PRes Φ), matchPat .testing n c p t σ v = .ok r →
      VisitScope c → VisitScope r.cx) ∧
    (∀ c ts v ps (a r : PRes Φ), subPats .testing n c ts v ps a = .ok r →
      VisitScope a.cx → VisitScope r.cx) ∧
    (∀ c x ts i fs ps σ v (r : PRes Φ), payload n c x ts i fs ps σ v = .ok r →
      VisitScope c → VisitScope r.cx) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩ <;> intros <;> rename_i run _ <;>
      simp [matchPat,subPats,payload,fuelErr,throw] at run
  | succ n ih =>
    obtain ⟨test,more,variant⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rintro c ⟨kind,pos⟩ t σ v r run h
      cases kind <;> rw [matchPat.eq_def] at run <;>
        simp only [Bind.bind,Except.bind,pure,Except.pure] at run
      all_goals
        repeat' first
          | exact variant _ _ _ _ _ _ _ _ _ run h
          | exact more _ _ _ _ _ _ run h
          | solve | cases run <;> first | exact h | exact h.bind _
          | split at run
    · rintro c ts v (_ | ⟨⟨j,q,t⟩,rest⟩) a r run h
      · rw [subPats.eq_def] at run; cases run; exact h
      rw [subPats.eq_def] at run
      simp only [Bind.bind,Except.bind] at run
      split at run <;> try contradiction
      rename_i u head
      exact more _ _ _ _ _ _ run (test _ _ _ _ _ u head h)
    · intro c x ts i fs ps σ v r run h
      rw [payload.eq_def] at run
      simp only [Bind.bind,Except.bind,pure,Except.pure] at run
      split at run <;> try contradiction
      split at run <;> try contradiction
      rename_i u fields
      cases run
      apply more _ _ _ _ _ u fields
      exact h.deeper

private theorem VisitScope.flat (bs : List (Nat × String)) (h : VisitScope c) :
    VisitScope (bs.foldl (fun next b => next.bind b.2) c) := by
  induction bs generalizing c with
  | nil => exact h
  | cons b bs ih => exact ih (h.bind b.2)

/-- A root starts in the corresponding committed statement scope.
Nested edges can reserve a temporary, bind names in a block, or
install the bindings of an ordered or flat match arm. -/
theorem visitScope (Γ : TyEnv) {actual e w}
    (path : BodyExpr.VisitPath rs cx actual d b e w n) :
    cx.active = [cx.key] ∧ cx.recs = [] ∧ Separate cx ∧ TupleTargets cx ∧ BodyStmt.Spare cx := by
  change VisitScope cx
  induction path
  case root =>
    rename_i _ _ _ r _ _ _ _ _ _ checked entry _
    obtain ⟨history⟩ := BodyHistory.checkedHistory checked
    have same := BodyHistory.recordingStartOfStable (w := history)
      (BodyHistory.resolvedInputStability history)
    have fixed := BodyStmt.stateEntry history same entry
    cases body : r.fn.body with
    | mk xs tail sp =>
      exact stmtScope (BodyStmt.StmtPath.root (Γ := Γ) fixed body)
  case predicate site => exact stmtScope site.path
  case returned site _ _ => exact stmtScope site.path
  case guard site => exact stmtScope site.path
  case guardLet site => exact stmtScope site.path
  -- seqFilter, seqValue, heldField, guarded and subset reserve one
  -- temporary, including the explicit fields of a computed base.
  all_goals
    first
      | assumption
      | solve | apply VisitScope.deeper; assumption
      -- ifThen and blockChild follow a checked prefix of named lets.
      | rename_i pos ih
        have names {j tail w u ss k cx a y t l} {c : Cx}
            (p : BodyExpr.NameVisit j tail w c u ss k cx a y t l) :
            VisitScope c → VisitScope cx := by
          induction p with
          | tailValue | rhs => exact id
          | later _ _ next => exact fun h => next (VisitScope.bind h _)
        exact names pos ih
      | case arm =>
          rename_i scope _ _ _ _ ih
          cases scope with
          | ordered _ run => exact (VisitScope.pattern _ _).1 _ _ _ _ _ _ run ih.deeper
          | flat => exact VisitScope.flat _ ih

structure BooleanInputs (rs : BodyLimits.RequestRoots st) (l d budget : Nat)
    (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (before : St) (whole : List SBinder)
    (ss : List SStmt) (tail : SExpr) (pos : Span) : Prop where
  domains : ∀ s, Check.enter.run before = .ok ((),s) →
      QuantChildren rs l d s whole budget Γ cx Φ
  body : ∀ s result m a u, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) whole false).run s = .ok (result,m) →
      (Check.blockAt (d+1) (.mk ss tail pos) (some .bool)).run m = .ok (a,u) →
      ∀ n Δ c, LocalBinders rs d s whole budget Δ cx m result [] n Φ Δ c →
      QuantPrefix Φ Γ cx whole budget n Δ c [] →
      BodyLimits.Scanned l cx (n-1) (.block false (.mk ss tail pos)) →
      ∃ t, trBlockAt n Φ Δ c .bool ss tail = .ok t

/-- Invert the selected visit and its successful scan together. The
body hypothesis sees exactly the checked block and the final prefix.
There is no additional assumption on list length or pattern lookup. -/
theorem scannedBoolean {before after : St} {w : Option Check.Ty} {raw v : V}
    {ss : List SStmt} {tail : SExpr} (all : Bool)
    (here : BodyExpr.ExprReached rs (d+1) before
      (.mk (.quant (if all then .all else .exists_) whole (.mk ss tail pos)) sp)
      w raw after v z (n+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (scan : BodyLimits.Scanned (l+1) cx (n+1) (.value (.mk
      (.quant (if all then .all else .exists_) whole (.mk ss tail pos)) sp)))
    (inputs : ∀ j k, d = j+1 → n = k+1 → BooleanInputs rs l j k Φ Γ cx before whole ss tail pos) :
    BodyExpr.Ready (n+1) Φ Γ cx
      (.mk (.quant (if all then .all else .exists_) whole (.mk ss tail pos)) sp) τ := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by
    rintro rfl
    have check := here.body
    rw [booleanRun] at check
    obtain ⟨_,_,_,inner,_⟩ := BodyHistory.scopeRun check
    obtain ⟨_,_,run,_⟩ := bindRun inner
    rw [Check.bindersAt] at run
    contradiction)
  obtain ⟨budget,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
    have h := (booleanScan all plain scan).room
    omega)
  obtain ⟨children,body⟩ := inputs d budget rfl rfl
  obtain ⟨active,noRecs,_⟩ := visitScope Γ here.path
  have visited := booleanScan all plain scan
  have room := visited.room
  refine boolean all here plain active (by omega) (by simp [noRecs])
    (fun s entry => scannedChildren here.finalState visited (children s entry)) ?_
  intro s result m a u entry binders checked n Δ c suffix path
  apply body s result m a u entry binders checked n Δ c suffix path
  obtain ⟨prior,eq,_,cost⟩ := suffix.prefixRun
  have final := visited.body
  rw [eq,List.append_nil,show budget+2-1-prior.length-2 = n-1 by omega] at final
  exact final

/-- The same checker step serves ordinary any and union. The union
probe may install a temporary between the domain and the write. -/
theorem BinderScan.separated
    (site : BinderScan a (domainWalk l) (n+2) (.mk p dom pos))
    (same : a.toCx = cx) (state : c.st = cx.st) (home : c.unit = cx.unit) (key : c.key = cx.key)
    (child : ∀ j e, domainWalk l a j e = .ok () → BodyLimits.Scanned l cx j (.value e))
    (sep : Separate c) (initial : BodyStmt.Frame s Γ c)
    (head : (bindersFrom d false acc [.mk p dom pos]).run s = .ok (result,z))
    (inputs : BinderInputs l d n Φ Γ cx c c s z p dom) :
    ∃ t σ, DomainChild n Φ Γ c p.sp dom t σ ∧
      ∀ Δ, BodyStmt.Preserves c Γ Δ → SeparatedBinding (n+1) Φ Δ c p t σ z := by
  obtain ⟨t,b,u,checked,note,write⟩ := binderWrite head
  obtain ⟨hist,domain,slots⟩ := inputs t b u checked note write
  have frame := afterNote (checkDomainFrame initial checked) note
  obtain ⟨σ,value,layout,pattern⟩ := site.domain same (state.trans (congrArg Cx.st same.symm))
    (home.trans (congrArg Cx.unit same.symm)) (key.trans (congrArg Cx.key same.symm))
    child checked note frame hist domain
  refine ⟨t,σ,value,?_⟩
  intro Δ keep
  cases write with
  | name write => exact separatedNameBinding sep (nameBinding (frame.preserve keep) sep write layout)
  | @tuple u ps sp write parts =>
    obtain ⟨targets,free⟩ := slots ps sp rfl
    exact tupleBinding (frame.preserve keep) sep targets free write parts layout
      (pattern rfl) (Nat.le_refl _)

private theorem anyUnit {bs} {Δ : TyEnv}
    (path : AnyPrefix Φ Γ cx whole budget n Δ c bs) : c.unit = cx.unit := by
  induction path with
  | start => rfl
  | ordinary _ _ _ bind _ _ ih => exact (bindUnit bind).trans ih
  | maps _ _ _ _ _ _ ih => exact ih

/-- The ordinary branch of AnyChildren. The action scan checks a
singleton here. A maps draw has its own scan and pick obligations. -/
theorem scannedAnyOrdinary {start : St} {Δ : TyEnv} {rest} {done : Bool}
    (parent : cx.st = st)
    (here : LocalBinders rs d start whole budget Δ cx s acc (.mk p dom pos :: rest) (n+1) Φ Δ c)
    (path : AnyPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest))
    (head : (bindersFrom d false acc [.mk p dom pos]).run s = .ok (result,z))
    (same : a.toCx = BodyStmt.scanCx cx)
    (run : BodyLimits.domains (domainWalk l) a (n+2) .set [.mk p dom pos] = .ok done)
    (child : ∀ j e, domainWalk l a j e = .ok () → BodyLimits.Scanned l (BodyStmt.scanCx cx) j (.value e))
    (inputs : BinderInputs l d n Φ Δ (BodyStmt.scanCx cx) c c s z p dom) :
    ∃ t σ, DomainChild n Φ Δ c p.sp dom t σ ∧ SeparatedBinding (n+1) Φ Δ c p t σ z := by
  have site := scanAtPrefix (mode := .set) (left := []) (n := n+1) (bs := [])
    (b := .mk p dom pos) rfl run rfl
  obtain ⟨t,σ,value,bind⟩ := site.separated same (here.sameState.trans parent.symm)
    (anyUnit (cx := cx) path) here.owner child path.separate here.frame head inputs
  exact ⟨t,σ,value,bind Δ (fun _ _ => rfl)⟩

/-- Bindings change the local names and temporary depth, while both
the guard and projection read the scanner's original caller. -/
theorem UnionPrefix.caller {bs} {Δ : TyEnv}
    (path : UnionPrefix Φ Γ cx whole budget n Δ c bs) :
    BodyStmt.caller c = BodyStmt.caller cx := by
  induction path with
  | start => rfl
  | step _ _ _ bind _ _ ih => exact (bindCaller bind).trans ih

theorem FilterRun.frame {filter : Option SExpr}
    (run : FilterRun d s b filter) (initial : BodyStmt.Frame s Γ c) :
    BodyStmt.Frame b Γ c := by
  cases filter with
  | none =>
    change b = s at run
    exact run.symm ▸ initial
  | some f =>
    obtain ⟨_,check⟩ := run
    exact frameAfterDomain initial (BodyExpr.exprPreserves check)

private theorem unionUnit {bs} {Δ : TyEnv}
    (path : UnionPrefix Φ Γ cx whole budget n Δ c bs) : c.unit = cx.unit := by
  have same := congrArg Cx.unit path.caller
  exact same

/-- The induction hypotheses at an actual union step. A nonfinal
binder may install mapDomain before the binding writes. -/
def UnionInputs (rs : BodyLimits.RequestRoots st) (l d : Nat) (s : St)
    (whole : List SBinder) (budget : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) : Prop :=
  ∀ start finish h r p dom pos rest n Δ c,
    LocalBinders rs d s whole budget Δ cx start h (.mk p dom pos :: rest) (n+1) Φ Δ c →
    UnionPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest) →
    (bindersFrom d false h [.mk p dom pos]).run start = .ok (r,finish) →
    BinderInputs l d n Φ Δ cx c c start finish p dom ∧
    ∀ t σ typed (u : Tm Φ Δ (.set σ)),
      binderDom (n+1) Φ Δ c p.sp dom = .ok (⟨.set σ,u⟩,t,typed) →
      (rest ≠ [] → ProbeBudget (n+1) Φ Δ c t typed) ∧
        BodyStmt.Preserves c Δ (unionBase (n+1) Φ Δ c t σ typed rest)

/-- UnionChildren needs the budget and preservation of the actual
probe. The checked domain and ordered writes follow from the same
indexed scan as the Boolean case, including the final binder. -/
theorem scannedUnionChildren {done : Bool}
    (parent : cx.st = st) (same : a.toCx = cx)
    (entries : BodyLimits.domains (domainWalk l) a (budget+1) .union whole = .ok done)
    (child : ∀ j e, domainWalk l a j e = .ok () → BodyLimits.Scanned l cx j (.value e))
    (children : UnionInputs rs l d s whole budget Φ Γ cx) :
    UnionChildren rs d s whole budget Φ Γ cx := by
  intro start finish h r p dom pos rest n Δ c here path head
  obtain ⟨inputs,probe⟩ := children _ _ _ _ _ _ _ _ _ _ _ here path head
  obtain ⟨prior,eq,_,cost⟩ := here.prefixRun
  rw [eq] at entries
  have site := scanAtPrefix (mode := .union) rfl entries cost
  obtain ⟨t,σ,value,bind⟩ := site.separated same (here.sameState.trans parent.symm)
    (unionUnit path) here.owner child path.separate here.frame head inputs
  obtain ⟨u,typed,read⟩ := value.term
  obtain ⟨paid,keep⟩ := probe t σ typed u read
  exact ⟨t,σ,u,typed,read,paid,bind _ keep⟩

variable {value : SExpr} {filter : Option SExpr} {w : Option Check.Ty}
  {raw v : V} {before after : St} {key : Span}

theorem UnionScan.children
    (scan : UnionScan cx (budget+1) l whole value)
    (parent : cx.st = st)
    (inputs : UnionInputs rs l d s whole budget Φ Γ cx) :
    UnionChildren rs d s whole budget Φ Γ cx := by
  obtain ⟨a,same,run,child⟩ := scan.entries
  exact scannedUnionChildren parent same run child inputs

structure ProjectionInputs (rs : BodyLimits.RequestRoots st) (l d budget : Nat)
    (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (before after : St) (whole : List SBinder)
    (value : SExpr) (filter : Option SExpr) (w : Option Check.Ty) : Prop where
  domains : ∀ s, Check.enter.run before = .ok ((),s) →
      UnionInputs rs l d s whole budget Φ Γ cx
  body : ∀ s r m u a y σ, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) whole false).run s = .ok (r,m) →
      FilterRun (d+1) m u filter →
      (Check.exprAt (d+1) value (elementWant w)).run u = .ok (a,y) →
      Front.lay st Front.layDepth a.ty = some σ → Check.leave.run y = .ok ((),after) →
      ∀ j Δ c, LocalBinders rs d s whole budget Δ cx m r [] j Φ Δ c →
      UnionPrefix Φ Γ cx whole budget j Δ c [] →
      (∀ f, filter = some f → BodyLimits.AtTypeScan l cx (j+1) f) →
      BodyLimits.AtTypeScan l cx (j+1) value → Projection (j+1) Φ Δ c σ value filter

/-- Filtering precedes checking the value, but both translations use
the same final binder prefix and the last binder's allowance. -/
theorem setAtUse
    (here : BodyExpr.BodyUse rs (d+1) before (.mk (.setOf value whole filter) sp)
      w raw after v z (n+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (read : cx.tyAt sp = .ok τ)
    (scan : BodyLimits.Scanned (l+1) cx (n+1) (.value (.mk (.setOf value whole filter) sp)))
    (inputs : ∀ j k, d = j+1 → n = k+1 →
      ProjectionInputs rs l j k Φ Γ cx before after whole value filter w) :
    BodyExpr.Ready (n+1) Φ Γ cx (.mk (.setOf value whole filter) sp) τ := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by
    rintro rfl
    obtain ⟨_,_,_,_,_,_,_,run,_⟩ := setRun here.finish.body
    rw [Check.bindersAt] at run
    contradiction)
  obtain ⟨budget,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
    have h := (setScan plain scan).2.1.room
    omega)
  obtain ⟨children,body⟩ := inputs d budget rfl rfl
  obtain ⟨active,noRecs,sep,_⟩ := visitScope Γ here.path
  obtain ⟨nonempty,union,test⟩ := setScan plain scan
  have room : whole.length ≤ budget := Nat.le_of_lt_succ union.room
  cases whole with
  | nil => contradiction
  | cons hd rest =>
    refine setComprehension here plain read active sep room (by simp [noRecs])
      (fun s entry => union.children here.finalState (children s entry)) ?_
    intro s r m u a y σ entry run guard checked lay leave j Δ c localBind path
    apply body s r m u a y σ entry run guard checked lay leave j Δ c localBind path
    all_goals
      obtain ⟨prior,eq,_,fuel⟩ := localBind.prefixRun
      rw [List.append_nil] at eq
      have paid : budget+2-1-(hd :: rest).length = j+1 := by rw [eq]; omega
      rw [← paid]
    · exact test
    · exact union.project

/-- Full visits can supply the read via type-write survival. -/
theorem scannedSet
    (here : BodyExpr.ExprReached rs (d+1) before (.mk (.setOf value whole filter) sp)
      w raw after v z (n+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (keep : BodyStmt.TypeWrite.Survives cx z sp)
    (scan : BodyLimits.Scanned (l+1) cx (n+1) (.value (.mk (.setOf value whole filter) sp)))
    (inputs : ∀ j k, d = j+1 → n = k+1 →
      ProjectionInputs rs l j k Φ Γ cx before after whole value filter w) :
    BodyExpr.Ready (n+1) Φ Γ cx (.mk (.setOf value whole filter) sp) τ :=
  setAtUse here.useBody plain (reachedLayout here keep) scan inputs

/-- The binder scope starts from this exact reached value, before
checking its first domain. Later domains use the actual prefix frame. -/
theorem binderEntry {e : SExpr}
    (here : BodyExpr.BodyUse rs d before e w raw after v z n Φ Γ cx τ)
    (entry : Check.enter.run before = .ok ((),s)) : BodyStmt.Frame s Γ cx := by
  have entered := here.toFrame.entered entry
  exact ⟨entered.unit,entered.owner,(visitScope Γ here.path).1,entered.recording,entered.scope⟩

/-- For a single name ranging over an expression, binderDom reads the
pattern table but returns the translated set unchanged. Its caller
already knows the layout from the checked result. -/
theorem BinderScan.valueDomain {e : SExpr} {a : BodyLimits.ScanCx}
    {pos : Span} {visit : BodyLimits.ValueVisit} {σ : Ty}
    (site : BinderScan a visit (k+2) (.mk p (.in_ e) pos)) (same : a.toCx = cx)
    (child : ∃ u, tr k Φ Γ cx e = .ok ⟨.set σ,u⟩) :
    ∃ stored, DomainChild k Φ Γ cx p.sp (.in_ e) stored σ := by
  obtain ⟨_,_,⟨stored,read,_⟩,_⟩ := site
  subst cx
  exact ⟨stored,read,child⟩

structure NameMapInputs (st : St) (l d k : Nat) (Φ : FnTyEnv) (Γ : TyEnv)
    (cx : Cx) (before after : St) (x : _root_.Surface.Ident) (pos : Span)
    (dom : _root_.Surface.Domain) (value : SExpr) (w : Option Check.Ty) : Prop where
  domain : ∀ s t b m σ, Check.enter.run before = .ok ((),s) →
      (Check.domainWantAt d dom (mapWants w).1).run s = .ok (t,b) →
      (Check.notePat pos t).run b = .ok ((),m) →
      Front.lay st Front.layDepth t = some σ →
      match dom with
      | .in_ e => ∀ i a, d = i+2 →
          (Check.exprAt i e ((mapWants w).1.map .set)).run s = .ok (a,b) →
          a.ty = .set t → BodyLimits.Scanned l cx k (.value e) →
          ∃ u, tr k Φ Γ cx e = .ok ⟨.set σ,u⟩
      | .type _ => PatternHistory m cx pos ∧ TypedInputs l k Φ Γ cx cx t σ
  body : ∀ s t b m u a y σ ξ, Check.enter.run before = .ok ((),s) →
      (Check.domainWantAt d dom (mapWants w).1).run s = .ok (t,b) →
      (Check.notePat pos t).run b = .ok ((),m) → (Check.bind x.text t).run m = .ok ((),u) →
      Check.leave.run y = .ok ((),after) → Front.lay st Front.layDepth t = some σ →
      BodyStmt.Frame u (Γ.extend (cx.name x.text) σ) (cx.bind x.text) →
      Separate (cx.bind x.text) →
      LiteralOperand d l (k+1) cx u value (mapWants w).2 a y ξ →
      ArgumentInput l (k+1) Φ (Γ.extend (cx.name x.text) σ) cx (cx.bind x.text) ξ value y

/-- A name-keyed map has one domain check with the expected key
type and one value under the resulting binding. The binding changes
the local environment while the scan uses the original caller. -/
theorem scannedMapName {x y : _root_.Surface.Ident} {kp path binder : Span}
    (here : BodyExpr.BodyUse rs (d+2) before
      (.mk (.mapOf (.mk (.path ⟨[y],kp⟩) key) value
        [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder]) sp) w raw after v z (k+2) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (read : cx.tyAt sp = .ok τ)
    (scan : BodyLimits.Scanned (l+1) cx (k+2) (.value (.mk
      (.mapOf (.mk (.path ⟨[y],kp⟩) key) value
        [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder]) sp)))
    (inputs : NameMapInputs st l d k Φ Γ cx before after x pos dom value w) :
    BodyExpr.Ready (k+2) Φ Γ cx (.mk (.mapOf (.mk (.path ⟨[y],kp⟩) key) value
      [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder]) sp) τ := by
  obtain ⟨domain,body⟩ := inputs
  have sep := (visitScope Γ here.path).2.2.1
  obtain ⟨same,paid,a,base,site,child⟩ := nameMapScan plain scan
  refine checkedMapName here plain read same sep ?_ ?_
  · intro s t b m σ entry run note layout
    have ih := domain s t b m σ entry run note layout
    have frame := afterNote (domainWantFrame (binderEntry here entry) run) note
    refine ⟨frame,?_⟩
    cases dom with
    | in_ e =>
      obtain ⟨i,u,depth,expr,set⟩ := mapDomainValue run
      exact site.valueDomain base (ih i u depth expr set (child k e (site.2.2.2.1 e rfl)))
    | type te =>
      obtain ⟨hist,ih⟩ := ih
      obtain ⟨read,_,_⟩ := site.checked (congrArg Cx.st base.symm) (congrArg Cx.unit base.symm)
        (congrArg Cx.key base.symm) note frame.recording frame.unit frame.owner hist
      refine ⟨t,read,?_⟩
      rw [← here.finalState] at layout
      exact typedChild site base (congrArg Cx.st base.symm) (congrArg Cx.unit base.symm)
        (congrArg Cx.key base.symm) read layout ih
  · intro s t b m u a y σ ξ entry run note write check leave keyTy valTy post separate
    have op : LiteralOperand d l (k+1) cx u value (mapWants w).2 a y ξ :=
      ⟨check,post.recording,by rwa [here.finalState],paid⟩
    exact op.atCaller rfl (body s t b m u a y σ ξ entry run note write leave keyTy post separate op)

/-- The key is checked without an expectation. Its recorded type is
therefore exact, including the component types and their order. -/
theorem tupleRead {keys : List SExpr} {cs : List Check.Ty} {r : History}
    (record : s.record = true)
    (run : (Check.bindersAt d whole false).run s = .ok (r,m))
    (visit : (Check.exprAt d (.mk (.tuple keys) key) none).run m = .ok (v,z))
    (shape : v.ty = .tuple cs) (keep : BodyStmt.TypeWrite.Survives cx z key) :
    cx.checkTy key = .ok (.tuple cs) := by
  have active := (((BodyHistory.Pass.step d).bindersAt whole false).run (b := true) run).record
  obtain ⟨t,hit,_,exactType⟩ := BodyStmt.TypeWrite.agreement visit (active.trans record) keep
  have eq : cx.tyAtRec cx.unit key = some (.tuple cs) := by
    rw [← shape,← exactType rfl]
    exact hit
  rw [Cx.checkTy,eq]
  rfl

/-- Projecting the key changes the names, environment and temporary
depth. It leaves the recording caller fixed for the value walk. -/
theorem KeyPrefix.caller {ts names whole i Δ}
    (path : KeyPrefix Γ cx ts whole i names Δ c) :
    BodyStmt.caller c = BodyStmt.caller cx := by
  induction path with
  | start => rfl
  | field _ _ ih => exact ih

/-- The value runs after all key writes, in exactly the context built
by trBinds. The scan still refers to the original map occurrence. -/
def KeyOperand (l k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (cs : List Check.Ty) (names : List String) (start finish : St)
    (kt vt : Ty) (value : SExpr) : Prop :=
  ∀ ts, kt = Front.tupTy ts → cs.mapM cx.lay = .ok ts →
    ∀ Δ c, KeyPrefix Γ cx ts names names.length [] Δ c →
      BodyStmt.Frame start Δ c → Separate c → Δ (cx.temp "mapKey") = some kt →
      ArgumentInput l k Φ Δ cx c vt value finish

theorem KeyOperand.term {cs names start finish kt vt}
    (child : KeyOperand l k Φ Γ cx cs names start finish kt vt value)
    (run : (Check.exprAt d value w).run start = .ok (v,finish))
    (layout : Front.lay cx.st Front.layDepth v.ty = some vt)
    (paid : BodyLimits.AtTypeScan l cx k value) :
    KeyValue k Φ Γ cx cs names start kt vt value := by
  intro ts ty fields Δ c path frame separate read
  have op : LiteralOperand d l k cx start value w v finish vt :=
    ⟨run,frame.recording,layout,paid⟩
  exact op.atCaller path.caller (child ts ty fields Δ c path frame separate read)

structure TupleMapInputs (rs : BodyLimits.RequestRoots st) (l d budget : Nat)
    (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (before after : St)
    (whole : List SBinder) (keys : List SExpr) (key : Span) (value : SExpr)
    (w : Option Check.Ty) : Prop where
  free : cx.temp "mapKey" ∉ cx.live
  children : ∀ s u r m a z' out cs j last b y σ ξ,
      Check.enter.run before = .ok ((),s) → Check.enter.run s = .ok ((),u) →
      (Check.bindersAt (d+1) whole false).run u = .ok (r,m) →
      (Check.exprAt (d+1) (.mk (.tuple keys) key) none).run m = .ok (a,z') →
      a.ty = .tuple cs → Check.leave.run z' = .ok ((),out) →
      (Check.bind "(key)" (.tuple cs)).run out = .ok ((),j) →
      (keyWrites ((whole.filterMap mapBinderName).zip cs)).run j = .ok ((),last) →
      (Check.exprAt (d+1) value (mapWants w).2).run last = .ok (b,y) →
      Check.leave.run y = .ok ((),after) →
      Front.lay st Front.layDepth (.tuple cs) = some σ →
      Front.lay st Front.layDepth b.ty = some ξ →
      BodyStmt.TypeWrite.Survives cx z' key ∧
      UnionInputs rs l d u whole budget Φ Γ cx ∧
      (∀ k, budget = k + whole.length → 0 < k →
        BodyLimits.AtTypeScan l cx (k+1) (.mk (.tuple keys) key) →
        BodyLimits.AtTypeScan l cx k value →
        (∀ Δ c, LocalBinders rs d u whole budget Δ cx m r [] k Φ Δ c →
          UnionPrefix Φ Γ cx whole budget k Δ c [] →
          ∃ t, trAt (k+1) Φ Δ c σ (.mk (.tuple keys) key) = .ok t) ∧
        KeyOperand l k Φ Γ cx cs (whole.filterMap mapBinderName) last y σ ξ value)

/-- The union checks the tuple one unit above the value. The second
scope installs the key alias and replays the projections at that
same arity before the value can use its remaining allowance. -/
theorem scannedTupleMap {keys : List SExpr}
    (here : BodyExpr.BodyUse rs (d+3) before
      (.mk (.mapOf (.mk (.tuple keys) key) value whole) sp)
      w raw after v z (budget+2) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (read : cx.tyAt sp = .ok τ)
    (scan : BodyLimits.Scanned (l+1) cx (budget+2) (.value (.mk
      (.mapOf (.mk (.tuple keys) key) value whole) sp)))
    (inputs : TupleMapInputs rs l d budget Φ Γ cx before after whole keys key value w) :
    BodyExpr.Ready (budget+2) Φ Γ cx
      (.mk (.mapOf (.mk (.tuple keys) key) value whole) sp) τ := by
  obtain ⟨free,children⟩ := inputs
  obtain ⟨active,noRecs,sep,_⟩ := visitScope Γ here.path
  obtain ⟨check,union,paid⟩ := tupleMapScan plain scan
  obtain ⟨k,pos,eq,first,last⟩ := tupleBudget whole paid
  have amount : budget = k + whole.length := by omega
  subst budget
  have project := union.project
  rw [first] at project
  rw [last] at paid
  refine checkedTupleMap here plain read check active sep free (by simp [noRecs]) ?_
  intro s u r m a z' out cs j endState b y σ ξ entry inner run visit shape exit slot fields
    body leave keyTy valTy
  obtain ⟨stored,inputs,ih⟩ := children s u r m a z' out cs j endState b y σ ξ
    entry inner run visit shape exit slot fields body leave keyTy valTy
  have record : u.record = true := by cases entry; cases inner; exact here.recording
  obtain ⟨keyTerm,child⟩ := ih k rfl pos project paid
  exact ⟨tupleRead record run visit shape stored,union.children here.finalState inputs,
    keyTerm,child.term body (by rwa [here.finalState]) paid⟩

/-- The key and binders are the original syntax. The scanner chooses
the name or tuple rule before the corresponding children are requested. -/
structure MapProjectionInputs (rs : BodyLimits.RequestRoots st) (l d n : Nat)
    (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (before after : St)
    (whole : List SBinder) (e value : SExpr) (w : Option Check.Ty) : Prop where
  name : ∀ j k (x y : _root_.Surface.Ident) kp path key pos binder dom,
    d = j+1 → n = k+1 → e = .mk (.path ⟨[y],kp⟩) key →
    whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] → y.text = x.text →
    NameMapInputs st l j k Φ Γ cx before after x pos dom value w
  tuple : ∀ j k keys key, d = j+2 → n = k+1 → e = .mk (.tuple keys) key →
    BodyLimits.keyMatches (.mk (.tuple keys) key) whole = true →
    TupleMapInputs rs l j k Φ Γ cx before after whole keys key value w

theorem mapProjectionAtUse {e : SExpr}
    (here : BodyExpr.BodyUse rs (d+1) before (.mk (.mapOf e value whole) sp)
      w raw after v z (n+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (read : cx.tyAt sp = .ok τ)
    (scan : BodyLimits.Scanned (l+1) cx (n+1) (.value (.mk (.mapOf e value whole) sp)))
    (inputs : MapProjectionInputs rs l d n Φ Γ cx before after whole e value w) :
    BodyExpr.Ready (n+1) Φ Γ cx (.mk (.mapOf e value whole) sp) τ := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by
    rintro rfl
    have check := here.finish.body
    rw [Check.exprBodyAt.eq_def] at check
    simp only [_root_.Surface.Expr.k,Check.mapOfAt.eq_1] at check
    contradiction)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mapRoom plain scan))
  cases mapShape scan with
  | @name x y kp path key pos binder dom same =>
    exact scannedMapName here plain read scan
      (inputs.name d k x y kp path key pos binder dom rfl rfl rfl rfl same)
  | @tuple keys key whole ok =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by
      rintro rfl
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ := tupleMapRun ok here.finish.body
      rw [Check.bindersAt] at run
      contradiction)
    exact scannedTupleMap here plain read scan (inputs.tuple j k keys key rfl rfl rfl ok)

/-- Full visits can supply the read via type-write survival. -/
theorem scannedMapProjection {e : SExpr}
    (here : BodyExpr.ExprReached rs (d+1) before (.mk (.mapOf e value whole) sp)
      w raw after v z (n+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (keep : BodyStmt.TypeWrite.Survives cx z sp)
    (scan : BodyLimits.Scanned (l+1) cx (n+1) (.value (.mk (.mapOf e value whole) sp)))
    (inputs : MapProjectionInputs rs l d n Φ Γ cx before after whole e value w) :
    BodyExpr.Ready (n+1) Φ Γ cx (.mk (.mapOf e value whole) sp) τ :=
  mapProjectionAtUse here.useBody plain (reachedLayout here keep) scan inputs

variable {x : _root_.Surface.Ident} {path binder bsp : Span} {ss : List SStmt} {tail : SExpr}

private theorem namedSeparate (sep : Separate cx) (x : String) :
    Separate ((cx.quantVar x).bind x) := by
  apply BodyStmt.Separate.bind
  unfold Cx.quantVar
  split
  · exact tupleSeparate (ps := []) (sp := default) cx
  · exact sep

/-- A named domain uses the element type that the checker bound.
Only a type domain also translates that type from the pattern table. -/
def NamedDomain (l d k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (s u : St) (x : _root_.Surface.Ident) (pos : Span) (dom : _root_.Surface.Domain)
    (t : Check.Ty) : Prop :=
  ∀ b m, (checkDomain d dom).run s = .ok (t,b) →
    (Check.notePat pos t).run b = .ok ((),m) → (Check.bind x.text t).run m = .ok ((),u) →
    DomainIH l d k Φ Γ cx cx s b dom t ∧
    (∀ te, dom = .type te → PatternHistory m cx pos)

/-- Both uses of a sum domain read the same pattern entry. For a
value domain the checked element layout comes from the enclosing
choice or from the surviving set expression in a sum. -/
theorem namedBinding {mode : BodyLimits.Mode} {u : St}
    (initial : BodyStmt.Frame s Γ cx)
    (other : (mode == .sequence) = false)
    (scan : NamedScan mode cx k l [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] block)
    (run : (checkDomain d dom).run s = .ok (t,b))
    (note : (Check.notePat pos t).run b = .ok ((),m))
    (write : (Check.bind x.text t).run m = .ok ((),u))
    (inputs : NamedDomain l d k Φ Γ cx s u x pos dom t)
    (element : ∀ e, dom = .in_ e → BodyLimits.Scanned l cx k (.value e) →
      ∃ σ, Front.lay cx.st Front.layDepth t = some σ) :
    ∃ σ stored, DomainChild k Φ Γ cx pos dom stored σ ∧
      (∀ te, dom = .type te → stored = t) ∧ Front.lay cx.st Front.layDepth t = some σ ∧
      BodyStmt.Frame u (Γ.extend ((cx.quantVar x.text).name x.text) σ) ((cx.quantVar x.text).bind x.text) := by
  obtain ⟨domain,hist⟩ := inputs b m run note write
  have frame := afterNote (checkDomainFrame initial run) note
  obtain ⟨a,same,entries,child⟩ := scan.entry
  have site := scanAtPrefix (left := []) (n := k+1) other entries rfl
  have typed : ∃ σ stored, DomainChild k Φ Γ cx pos dom stored σ ∧
      (∀ te, dom = .type te → stored = t) ∧ Front.lay cx.st Front.layDepth t = some σ := by
    cases dom with
    | in_ e =>
      have paid := child k e (site.2.2.2.1 e rfl)
      obtain ⟨σ,layout⟩ := element e rfl paid
      obtain ⟨i,v,depth,expr,set⟩ := domainValue run
      obtain ⟨stored,value⟩ := site.valueDomain same (domain σ layout i v depth expr set paid)
      exact ⟨σ,stored,value,by intros; contradiction,layout⟩
    | type te =>
      obtain ⟨σ,value,layout,_⟩ := site.domain same (congrArg Cx.st same.symm)
        (congrArg Cx.unit same.symm) (congrArg Cx.key same.symm) child run note frame (hist te rfl) domain
      exact ⟨σ,t,value,fun _ _ => rfl,layout⟩
  obtain ⟨σ,stored,value,eq,layout⟩ := typed
  obtain ⟨_,_,_,hit,_,scope,_⟩ :=
    quantNameBinding (Φ := Φ) (k := k) (pos := path) (sp := pos) frame write layout
  cases hit
  exact ⟨σ,stored,value,eq,layout,scope⟩

private theorem chooseRun :
    Check.exprBodyAt (d+1) (.mk (.quant .choose whole block) sp) w =
      Check.scope (do
        let (ts,_) ← Check.bindersAt d whole false
        let _ ← Check.blockAt d block (some .bool)
        return { ty := ts.head! }) := by
  rw [Check.exprBodyAt.eq_def]
  rfl

structure ChooseChildren (l d k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (before after : St) (x : _root_.Surface.Ident) (path pos : Span) (dom : _root_.Surface.Domain)
    (binder : Span) (ss : List SStmt) (tail : SExpr) (bsp : Span) (τ : Ty) : Prop where
  domain : ∀ s t u, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] false).run s =
        .ok (([t],[]),u) →
      NamedDomain l d k Φ Γ cx s u x pos dom t
  body : ∀ s t u a y, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] false).run s =
        .ok (([t],[]),u) →
      (Check.blockAt (d+1) (.mk ss tail bsp) (some .bool)).run u = .ok (a,y) →
      Check.leave.run y = .ok ((),after) → Front.lay cx.st Front.layDepth t = some τ →
      BodyStmt.Frame u (Γ.extend ((cx.quantVar x.text).name x.text) τ) ((cx.quantVar x.text).bind x.text) →
      Separate ((cx.quantVar x.text).bind x.text) →
      BodyLimits.Scanned l cx k (.block false (.mk ss tail bsp)) →
      ∃ r, trBlockAt (k+1) Φ (Γ.extend ((cx.quantVar x.text).name x.text) τ)
        ((cx.quantVar x.text).bind x.text) .bool ss tail = .ok r

/-- A choice returns the sole binder type. The checked predicate runs
at the fresh target selected by quantVar, including under shadowing. -/
theorem chooseAtUse
    (here : BodyExpr.BodyUse rs (d+1) before
      (.mk (.quant .choose whole (.mk ss tail bsp)) sp)
      w raw after v z (n+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (scan : BodyLimits.Scanned (l+1) cx (n+1) (.value (.mk
      (.quant .choose whole (.mk ss tail bsp)) sp)))
    (inputs : ∀ j k x path pos dom binder, d = j+1 → n = k+1 →
      whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
      ChooseChildren l j k Φ Γ cx before after x path pos dom binder ss tail bsp τ) :
    BodyExpr.Ready (n+1) Φ Γ cx (.mk (.quant .choose whole (.mk ss tail bsp)) sp) τ := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by
    rintro rfl
    have check := here.finish.body
    rw [chooseRun] at check
    obtain ⟨_,_,_,inner,_⟩ := BodyHistory.scopeRun check
    obtain ⟨_,_,run,_⟩ := bindRun inner
    rw [Check.bindersAt] at run
    contradiction)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (namedRoom false scan))
  obtain ⟨x,path,pos,dom,binder,rfl⟩ := (namedScan false plain scan).form
  obtain ⟨domain,body⟩ := inputs d k x path pos dom binder rfl rfl rfl
  have visits := namedScan false plain scan
  have check := here.finish.body
  rw [chooseRun] at check
  obtain ⟨s,y,entry,inside,leave⟩ := BodyHistory.scopeRun check
  obtain ⟨⟨ts,parts⟩,u,binders,rest⟩ := bindRun inside
  obtain ⟨a,q,block,ret⟩ := bindRun rest
  obtain ⟨t,b,m,run,note,write,eq⟩ := nameRun (bindersRun ▸ binders)
  cases eq
  have result : ({ty := t} : V) = raw ∧ q = y := by
    cases ret
    exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := result
  have same := (here.finish.layout st Front.layDepth).symm.trans here.layout
  obtain ⟨σ,_,value,_,layout,scope⟩ := namedBinding (binderEntry here entry) (by rfl)
    visits run note write (domain s t u entry binders)
    (fun _ _ _ => ⟨τ,by rw [here.finalState]; exact same⟩)
  rw [here.finalState] at layout
  cases Option.some.inj (layout.symm.trans same)
  rw [← here.finalState] at layout
  exact choose plain value (body s t u a q entry binders block leave layout scope
    (namedSeparate (visitScope Γ here.path).2.2.1 x.text) visits.body)

/-- Specialize the body translation to a full checker visit. -/
theorem scannedChoose
    (here : BodyExpr.ExprReached rs (d+1) before
      (.mk (.quant .choose whole (.mk ss tail bsp)) sp)
      w raw after v z (n+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (scan : BodyLimits.Scanned (l+1) cx (n+1) (.value (.mk
      (.quant .choose whole (.mk ss tail bsp)) sp)))
    (inputs : ∀ j k x path pos dom binder, d = j+1 → n = k+1 →
      whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
      ChooseChildren l j k Φ Γ cx before after x path pos dom binder ss tail bsp τ) :
    BodyExpr.Ready (n+1) Φ Γ cx (.mk (.quant .choose whole (.mk ss tail bsp)) sp) τ :=
  chooseAtUse here.useBody plain scan inputs

private theorem sumRun
    (run : (Check.exprBodyAt (d+1) (.mk (.quant .sum whole block) sp) w).run before =
      .ok (raw,after)) :
    ∃ s r u a y, Check.enter.run before = .ok ((),s) ∧
      (Check.bindersAt d whole true).run s = .ok (r,u) ∧
      (Check.blockAt d block none).run u = .ok (a,y) ∧
      Check.isInt a.ty = true ∧ raw.ty = (if a.ty == .nat then .nat else .int) ∧
      Check.leave.run y = .ok ((),after) := by
  rw [Check.exprBodyAt.eq_def] at run
  obtain ⟨s,y,entry,inside,leave⟩ := BodyHistory.scopeRun run
  obtain ⟨r,u,binders,more⟩ := bindRun inside
  obtain ⟨a,q,body,ret⟩ := bindRun more
  cases num : Check.isInt a.ty <;>
    simp only [num,Bool.false_eq_true,↓reduceIte] at ret
  · obtain ⟨_,_,_,bad⟩ := bindRun ret
    obtain ⟨_,_,absurd,_⟩ := bindRun bad
    contradiction
  · cases ret
    exact ⟨_,_,_,_,_,entry,binders,body,num,rfl,leave⟩

/-- A successful quantifier body fixes the result before the expected
type continuation runs, including for an intrinsic visit. -/
theorem booleanResult (all : Bool)
    (run : (Check.exprBodyAt (d+1)
      (.mk (.quant (if all then .all else .exists_) whole block) sp) w).run before =
        .ok (raw,after)) : raw.ty = .bool := by
  rw [booleanRun] at run
  obtain ⟨_,_,_,inside,_⟩ := BodyHistory.scopeRun run
  obtain ⟨⟨_,_⟩,_,_,more⟩ := bindRun inside
  obtain ⟨_,_,_,ret⟩ := bindRun more
  have eq : ({ty := .bool} : V) = raw := (Prod.mk.inj (Except.ok.inj ret)).1
  rw [← eq]

theorem sumResult
    (run : (Check.exprBodyAt (d+1) (.mk (.quant .sum whole block) sp) w).run before =
      .ok (raw,after)) : raw.ty = .nat ∨ raw.ty = .int := by
  obtain ⟨_,_,_,_,_,_,_,_,_,result,_⟩ := sumRun run
  rw [result]
  split <;> simp

/-- Use the scanned key shape to invert both routes of the map checker.
Neither route needs the later survival of the comprehension's recording. -/
theorem mapProjectionResult {e : SExpr}
    (scan : BodyLimits.Scanned (l+1) cx (n+1) (.value (.mk (.mapOf e value whole) sp)))
    (run : (Check.exprBodyAt (d+1) (.mk (.mapOf e value whole) sp) w).run before =
      .ok (raw,after)) : ∃ k t, raw.ty = .map k t := by
  cases d with
  | zero =>
    rw [Check.exprBodyAt.eq_def] at run
    simp only [_root_.Surface.Expr.k,Check.mapOfAt.eq_1] at run
    contradiction
  | succ d =>
    cases mapShape scan with
    | name same =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,result,_⟩ := mapNameRun same run
      exact ⟨_,_,result⟩
    | tuple ok =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,result,_⟩ := tupleMapRun ok run
      exact ⟨_,_,result⟩

/-- With a non-sequence operand the successful sum run also checks
as an ordinary set binder. Both runs start with the very same exprAt. -/
private theorem sumAsSet {u : St}
    (run : (Check.bindersAt (d+1) [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] true).run s =
      .ok (result,u))
    (exclude : ∀ e i a b t, dom = .in_ e → d = i+1 →
      (Check.exprAt i e none).run s = .ok (a,b) → a.ty ≠ .seq t) :
    (Check.bindersAt (d+1) [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] false).run s =
      .ok (result,u) := by
  rw [bindersRun] at run ⊢
  cases dom with
  | type => exact run
  | in_ e =>
    simp only [bindersFrom,List.forIn_cons,List.forIn_nil,bind_assoc] at run ⊢
    obtain ⟨t,b,check,rest⟩ := bindRun run
    have ordinary : (Check.valueDomainAt d e none false).run s = .ok (t,b) := by
      cases d with
      | zero => rw [Check.valueDomainAt.eq_def] at check; contradiction
      | succ i =>
        rw [Check.valueDomainAt.eq_def] at check ⊢
        obtain ⟨a,q,expr,tail⟩ := bindRun check
        have same : (Check.exprAt i e none).run s = .ok (a,q) := expr
        rw [StateT.run_bind]
        simp only [Bool.false_eq_true,↓reduceIte,Option.map_none,same,Bind.bind,Except.bind]
        cases ty : a.ty <;> simp only [ty] at tail ⊢
        case seq => exact False.elim (exclude e i a q _ rfl rfl same ty)
        all_goals exact tail
    rw [StateT.run_bind,ordinary]
    exact rest

private theorem sumFrame {σ : Ty} {u : St}
    (free : cx.temp "sa" ∉ cx.live)
    (frame : BodyStmt.Frame m Γ cx)
    (write : (Check.bind x.text t).run m = .ok ((),u))
    (layout : Front.lay cx.st Front.layDepth t = some σ) :
    BodyStmt.Frame u ((Γ.extend (cx.temp "sa") (.pair .int (.set σ))).extend
      ((cx.quantVar x.text).name x.text) σ) ((cx.quantVar x.text).deeper.bind x.text) := by
  have keep : BodyStmt.Preserves cx Γ (Γ.extend (cx.temp "sa") (.pair .int (.set σ))) := by
    intro y h
    have ne : y ≠ cx.temp "sa" := by rintro rfl; contradiction
    simp [TyEnv.extend,ne]
  obtain ⟨_,_,_,hit,_,post,_⟩ := quantNameBinding (Φ := .empty) (k := 0)
    (sp := default) (pos := default) (frame.preserve keep) write layout
  cases hit
  exact ⟨post.unit,post.owner,post.active,post.recording,post.scope.receiver,post.scope.visible⟩

/-- The sum body has distinct ordinary and recursive target environments.
The second domain runs at the same allowance under the recursive function
binding, with no accumulator in its variable environment. -/
def SumInputs (l d k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (s b : St)
    (x : String) (dom : _root_.Surface.Domain) (t : Check.Ty) (σ : Ty)
    (ss : List SStmt) (tail : SExpr) : Prop :=
  let scope := cx.quantVar x
  let v := scope.name x
  let arg := Ty.pair .int (.set σ)
  let recFns := Φ.extend (cx.temp "sum") arg .int
  (∃ u, trBlockAt (k+1) Φ (Γ.extend v σ) (scope.bind x) .int ss tail = .ok u) ∧
  (∃ u, trBlockAt (k+1) recFns ((Γ.extend (cx.temp "sa") arg).extend v σ)
    (scope.deeper.bind x) .int ss tail = .ok u) ∧
  DomainIH l d k recFns Γ cx cx.deeper s b dom t

structure SumChildren (l d k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (before after : St) (x : _root_.Surface.Ident) (path pos : Span) (dom : _root_.Surface.Domain)
    (binder : Span) (ss : List SStmt) (tail : SExpr) (bsp : Span) : Prop where
  keep : ∀ s e i a b, Check.enter.run before = .ok ((),s) → dom = .in_ e → d = i+1 →
      (Check.exprAt i e none).run s = .ok (a,b) → BodyStmt.TypeWrite.Survives cx b e.sp
  free : cx.temp "sa" ∉ cx.live
  domain : ∀ s t u, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] true).run s =
        .ok (([t],[]),u) →
      NamedDomain l d k Φ Γ cx s u x pos dom t
  body : ∀ s t b m u a y σ, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] true).run s =
        .ok (([t],[]),u) →
      (checkDomain d dom).run s = .ok (t,b) →
      (Check.notePat pos t).run b = .ok ((),m) → (Check.bind x.text t).run m = .ok ((),u) →
      (Check.blockAt (d+1) (.mk ss tail bsp) none).run u = .ok (a,y) →
      Check.isInt a.ty = true → Check.leave.run y = .ok ((),after) →
      Front.lay cx.st Front.layDepth t = some σ →
      BodyStmt.Frame u (Γ.extend ((cx.quantVar x.text).name x.text) σ) ((cx.quantVar x.text).bind x.text) →
      BodyStmt.Frame u ((Γ.extend (cx.temp "sa") (.pair .int (.set σ))).extend
        ((cx.quantVar x.text).name x.text) σ) ((cx.quantVar x.text).deeper.bind x.text) →
      Separate ((cx.quantVar x.text).bind x.text) →
      BodyLimits.Scanned l cx k (.block false (.mk ss tail bsp)) →
      SumInputs l d k Φ Γ cx s b x.text dom t σ ss tail

/-- Recover the actual sum check before applying the two translations.
The surviving operand recording excludes a sequence on this visit. -/
theorem scannedSum
    (here : BodyExpr.ExprReached rs (d+1) before
      (.mk (.quant .sum whole (.mk ss tail bsp)) sp)
      w raw after v z (n+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (scan : BodyLimits.Scanned (l+1) cx (n+1) (.value (.mk
      (.quant .sum whole (.mk ss tail bsp)) sp)))
    (inputs : ∀ j k x path pos dom binder, d = j+1 → n = k+1 →
      whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
      SumChildren l j k Φ Γ cx before after x path pos dom binder ss tail bsp) :
    BodyExpr.Ready (n+1) Φ Γ cx (.mk (.quant .sum whole (.mk ss tail bsp)) sp) τ := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by
    rintro rfl
    obtain ⟨_,_,_,_,_,_,run,_⟩ := sumRun here.body
    rw [Check.bindersAt] at run
    contradiction)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (namedRoom true scan))
  obtain ⟨x,path,pos,dom,binder,rfl⟩ := (namedScan true plain scan).form
  obtain ⟨keep,free,domain,body⟩ := inputs d k x path pos dom binder rfl rfl rfl
  have visits := namedScan true plain scan
  obtain ⟨s,r,u,a,y,entry,binders,block,num,result,leave⟩ := sumRun here.body
  have same := here.toTrace.intrinsicLayout.trans here.layout
  rw [result] at same
  have ty : Ty.int = τ := Option.some.inj (by split at same <;> exact same)
  subst τ
  have ordinary := sumAsSet binders (by
    intro e i v b t eq depth expr seq
    have record : s.record = true := by cases entry; exact here.recording
    obtain ⟨_,hit,_,typed⟩ := BodyStmt.TypeWrite.agreement expr record
      (keep s e i v b entry eq depth expr)
    rw [typed rfl,seq] at hit
    subst dom
    exact sumNotSequence visits hit)
  obtain ⟨t,b,m,run,note,write,rfl⟩ := nameRun (bindersRun ▸ ordinary)
  have inputs := domain s t u entry binders
  have initial := binderEntry here.useBody entry
  obtain ⟨σ,stored,value,eq,layout,scope⟩ := namedBinding initial (by rfl) visits run note write inputs
    (by
      intro e form paid
      subst dom
      obtain ⟨i,p,depth,expr,set⟩ := domainValue run
      obtain ⟨_,hit,_,typed⟩ := BodyStmt.TypeWrite.agreement expr initial.recording
        (keep s e i p b entry rfl depth expr)
      rw [typed rfl,set] at hit
      obtain ⟨_,lay⟩ := scannedLayout paid hit
      obtain ⟨σ,_,layout⟩ := setLayout lay
      exact ⟨σ,layout⟩)
  have recScope := sumFrame free (afterNote (checkDomainFrame initial run) note) write layout
  obtain ⟨simple,step,second⟩ := body s t b m u a y σ entry binders run note write block num
    leave layout scope recScope (namedSeparate (visitScope Γ here.path).2.2.1 x.text) visits.body
  apply sum plain value
  refine ⟨simple,step,value.1,?_⟩
  obtain ⟨ctx,base,entries,child⟩ := visits.entry
  have site := scanAtPrefix (mode := .sum) (left := []) (n := k+1) rfl entries rfl
  specialize second σ layout
  cases dom with
  | in_ e =>
    obtain ⟨i,p,depth,expr,set⟩ := domainValue run
    exact second i p depth expr set (child k e (site.2.2.2.1 e rfl))
  | type te =>
    cases eq te rfl
    exact typedChild (c := cx.deeper) site base (congrArg Cx.st base).symm
      (congrArg Cx.unit base).symm (congrArg Cx.key base).symm value.1 layout second

variable {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {state : Check.Ty} {set : SExpr}

/-- A random step translates a set and a value block, even in an
action. Both visits use the allowance left after action dispatch. -/
theorem scannedRandom
    (initial : BodyStmt.Frame before Γ cx) (sep : Separate cx)
    (domain : ∀ i a m t, d = i+1 → (Check.exprAt i set none).run before = .ok (a,m) →
      a.ty = .set t → BodyLimits.Scanned l (BodyStmt.scanCx cx) k (.value set) →
      ∃ σ u, Front.lay cx.st Front.layDepth t = some σ ∧
        tr k Φ Γ cx set = .ok ⟨.set σ,u⟩)
    (body : ∀ t σ m s u a y,
      (Check.valueDomainAt d set none false).run before = .ok (t,m) →
      Front.lay cx.st Front.layDepth t = some σ → Check.enter.run m = .ok ((),s) →
      (Check.bind x.text t).run s = .ok ((),u) →
      (Check.blockAt d (.mk ss tail bsp) (some state)).run u = .ok (a,y) →
      Check.leave.run y = .ok ((),after) →
      BodyStmt.Frame u (Γ.extend (cx.name x.text) σ) (cx.bind x.text) →
      Separate (cx.bind x.text) →
      BodyLimits.Scanned l (BodyStmt.scanCx cx) k (.block false (.mk ss tail bsp)) →
      ∃ r, trBlock k Φ (Γ.extend (cx.name x.text) σ) (cx.bind x.text) ss tail = .ok ⟨τ,r⟩) :
    BodyStmt.LeafChildren Γ cx alg out state τ (d+1) (l+1) (k+1) before after
      (.mk (.random x set (.mk ss tail bsp)) sp) := by
  intro run scan
  unfold BodyLimits.Scanned at scan
  obtain ⟨_,_,more⟩ := BodyLimits.splitRun scan
  obtain ⟨_,paid,final⟩ := BodyLimits.splitRun more
  rw [Check.stepAt] at run
  obtain ⟨t,m,source,scope⟩ := bindRun run
  obtain ⟨s,z,entry,inside,leave⟩ := BodyHistory.scopeRun scope
  obtain ⟨_,u,write,block⟩ := bindRun inside
  obtain ⟨a,y,checked,done⟩ := bindRun block
  cases done
  obtain ⟨i,p,depth,expr,setTy⟩ := domainValue (d := d) (e := set) source
  obtain ⟨σ,v,layout,read⟩ := domain i p m t depth expr setTy paid
  have frame := checkDomainFrame (d := d) (dom := .in_ set) initial source
  have entered : BodyStmt.Frame s Γ cx := by
    cases entry
    exact ⟨frame.unit,frame.owner,frame.active,frame.recording,frame.scope.receiver,frame.scope.visible⟩
  have post := entered.afterChoice (Δ := Γ) sep (fun _ _ => rfl) write layout
  obtain ⟨r,term⟩ := body t σ m s u a _ source layout entry write checked leave post
    (sep.bind x.text) final
  exact ⟨σ,v,r,read,term⟩

/-- The translator and the shared scan select the same map draw,
including both source operands. Argument labels do not affect it. -/
theorem choiceDispatch {item : SBinder} {keys vals : SExpr} :
    BodyLimits.Failure.ChoiceMap item keys vals ↔
      ∃ name, mapsBinder item = some (name,keys,vals) := by
  constructor
  · intro shape
    cases shape with
    | draw simple maps =>
      obtain ⟨a,b,c,d,e,pos,rfl⟩ := maps
      unfold BodyLimits.simple at simple
      split at simple
      · exact ⟨_,rfl⟩
      · contradiction
  · rintro ⟨name,hit⟩
    unfold mapsBinder at hit
    split at hit
    · rename_i _ _ _ id _ _ _ _ _ _ _ _
      split at hit
      · rename_i same
        cases hit
        apply BodyLimits.Failure.ChoiceMap.draw rfl
        obtain ⟨text,sp⟩ := id
        have eq : text = "maps" := eq_of_beq same
        subst text
        exact ⟨_,_,_,_,_,_,rfl⟩
      · contradiction
    · contradiction

/-- The map draw uses the two operands checked inside the call.
The second state precedes the recording of the enclosing expression.
Even when the caller supplies an annotation, the operand checks
themselves are positional and have no expected type. -/
structure DrawCheck (d : Nat) (start : St) (e : SExpr) (w : Option Check.Ty)
    (v : V) (out : St) (keys vals : SExpr) (i : Nat) (raw : V) (last : St)
    (a : V) (mid : St) (b : V) (x y : Check.Ty) : Prop where
  depth : d = i+4
  trace : BodyExpr.Trace (i+2) start e w raw last v out
  key : (Check.exprAt i keys none).run start = .ok (a,mid)
  value : (Check.exprAt i vals none).run mid = .ok (b,last)
  keyType : a.ty = .set x
  valueType : b.ty = .set y
  result : raw.ty = .set (.map x y)

theorem drawCheck {start out : St} {e keys vals : SExpr} {v : V} {w : Option Check.Ty}
    (maps : BodyStmt.Maps e keys vals)
    (run : (Check.exprAt d e w).run start = .ok (v,out)) :
    ∃ i raw last a mid b x y, DrawCheck d start e w v out keys vals i raw last a mid b x y := by
  obtain ⟨pos,path,fn,l,r,s,rfl⟩ := maps
  obtain ⟨j,raw,last,depth,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  cases j with
  | zero => rw [Check.exprBodyAt.eq_1] at body; contradiction
  | succ j =>
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    cases j with
    | zero => rw [Check.callExprAt.eq_1] at body; contradiction
    | succ i =>
      obtain ⟨rfl,rfl,a,mid,b,x,y,left,right,kt,vt,result⟩ := mapsRun body
      exact ⟨i,raw,last,a,mid,b,x,y,depth,trace,left,right,kt,vt,result⟩

/-- Unwrap the result at one more fuel than the domain layout,
so that taking the set element does not spend the map's allowance. -/
theorem DrawCheck.layouts {start out last mid : St} {e keys vals : SExpr}
    {i : Nat} {w : Option Check.Ty} {v raw a b : V} {x y t : Check.Ty} {τ : Ty}
    (draw : DrawCheck d start e w v out keys vals i raw last a mid b x y)
    (set : v.ty = .set t) (layout : Front.lay st Front.layDepth t = some τ) :
    ∃ kt vt, τ = .map kt vt ∧ Front.lay st Front.layDepth x = some kt ∧
      Front.lay st Front.layDepth y = some vt := by
  have same : Front.lay st (Front.layDepth+1) raw.ty =
      Front.lay st (Front.layDepth+1) v.ty := by
    cases w with
    | none => rw [draw.trace.resultEq]
    | some t =>
      exact (BodyExpr.compatibleLayout (draw.trace.accepts t rfl)).trans
        draw.trace.expectedLayout.symm
  rw [draw.result,set,Front.lay,Front.lay,layout] at same
  cases hit : Front.lay st Front.layDepth (.map x y) with
  | none => rw [hit] at same; contradiction
  | some ty =>
    rw [hit] at same
    cases same
    exact mapLayout hit

private theorem scannedArg {start stop : St} {e : SExpr} {a : V} {x : Check.Ty}
    (scan : BodyLimits.Scanned l cx n (.value e))
    (run : (Check.exprAt d e none).run start = .ok (a,stop))
    (ty : a.ty = .set x) (active : start.record = true)
    (keep : BodyStmt.TypeWrite.Survives cx stop e.sp) :
    ∃ σ, Front.lay cx.st (Front.layDepth-1) x = some σ := by
  obtain ⟨_,read,_,same⟩ := BodyStmt.TypeWrite.agreement run active keep
  obtain ⟨_,layout⟩ := scannedLayout scan read
  rw [same rfl,ty,show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay] at layout
  cases hit : Front.lay cx.st (Front.layDepth-1) x with
  | none => rw [hit] at layout; contradiction
  | some σ => exact ⟨_,rfl⟩

/-- The scan skips the maps call itself. The two set operands each
pay one layout step, exactly enough to build the map at full depth. -/
theorem DrawCheck.domainLayout {start out last mid : St} {e keys vals : SExpr}
    {i : Nat} {v raw a b : V} {x y t : Check.Ty}
    (draw : DrawCheck d start e none v out keys vals i raw last a mid b x y)
    (set : v.ty = .set t) (active : start.record = true)
    (left : BodyLimits.Scanned l cx n (.value keys))
    (right : BodyLimits.Scanned l cx n (.value vals))
    (keyWrite : BodyStmt.TypeWrite.Survives cx mid keys.sp)
    (valueWrite : BodyStmt.TypeWrite.Survives cx last vals.sp) :
    ∃ τ, Front.lay cx.st Front.layDepth t = some τ := by
  have next := (((BodyHistory.Pass.step i).exprAt _ _).run (b := true) draw.key).record.trans active
  obtain ⟨kt,kl⟩ := scannedArg left draw.key draw.keyType active keyWrite
  obtain ⟨vt,vl⟩ := scannedArg right draw.value draw.valueType next valueWrite
  rw [draw.trace.resultEq] at set
  change raw.ty = .set t at set
  rw [draw.result] at set
  cases set
  refine ⟨.map kt vt,?_⟩
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay,kl]
  simp [vl]

/-- Source enumeration must account for every concrete key returned
by closedElems. A symbolic fallback makes no pick requests. -/
def PickInputs (l n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (base c : Cx)
    {kt : Ty} (vt : Ty) (keys vals : SExpr) (u : Tm Φ Γ (.set kt)) : Prop :=
  ∀ ks : List (Tm Φ Γ kt), closedElems "maps" kt u.e = .ok ks →
    BodyLimits.enumeration base keys = .ok (.closed ks.length) ∧
    (∀ i, i < ks.length → c.temp s!"pick{i}" ∉ c.live) ∧
    ∀ pre i rest, List.range ks.length = pre ++ i :: rest →
      BodyStmt.Preserves c Γ (pickEnv c vt Γ pre) →
      BodyLimits.AtTypeScan l base (n-ks.length) vals →
      n-ks.length ≤ n-1-pre.length →
      ∃ v, trAt (n-1-pre.length) Φ (pickEnv c vt Γ pre) c (.set vt) vals = .ok v

theorem scannedPicks {kt vt : Ty} {keys vals : SExpr} {u : Tm Φ Γ (.set kt)}
    (visits : PickVisits l cx (n+1) keys vals)
    (child : PickInputs l n Φ Γ cx c vt keys vals u)
    (ks : List (Tm Φ Γ kt)) (closed : closedElems "maps" kt u.e = .ok ks) :
    ClosedPicks Φ Γ c n ks.length vt vals := by
  obtain ⟨count,fresh,reads⟩ := child ks closed
  obtain ⟨room,last⟩ := visits.paid _ count
  refine ⟨room,fresh,?_⟩
  intro pre i rest eq keep
  have length := congrArg List.length eq
  simp only [List.length_range,List.length_append,List.length_cons] at length
  exact reads pre i rest eq keep (last (by omega)) (by omega)

private theorem mapName {name : String} {keys vals : SExpr}
    (dispatch : mapsBinder (.mk p dom pos) = some (name,keys,vals)) :
    ∃ id path pat e,
      p = .mk (.path ⟨[id],path⟩) pat ∧ id.text = name ∧ dom = .in_ e := by
  generalize h : _root_.Surface.Binder.mk p dom pos = item at dispatch
  unfold mapsBinder at dispatch
  split at dispatch
  · split at dispatch
    · cases dispatch
      cases h
      exact ⟨_,_,_,_,rfl,rfl,rfl⟩
    · contradiction
  · contradiction

/-- The draw case requested by ActionLetChildren. The same closed-pick
argument works at statement depth and at the smaller any binder depth. -/
theorem scannedDraw {name : String} {keys vals : SExpr}
    (scan : BodyLimits.PicksScan (BodyStmt.scanCx cx) n keys vals)
    (children :
      BodyLimits.Scanned 1000 (BodyStmt.scanCx cx) (n-1) (.value keys) →
      BodyLimits.Scanned 1000 (BodyStmt.scanCx cx) (n-1) (.value vals) →
      ∃ (kt vt : Ty) (u : Tm Φ Γ (.set kt)) (w : Tm Φ Γ (.set vt)),
        τ = .map kt vt ∧ tr (n-1) Φ Γ cx keys = .ok ⟨.set kt,u⟩ ∧
        tr (n-1) Φ Γ cx vals = .ok ⟨.set vt,w⟩ ∧
        PickInputs 1000 (n-1) Φ Γ (BodyStmt.scanCx cx) cx vt keys vals u) :
    BodyStmt.MapsChild Φ Γ cx n alg name keys vals τ := by
  have visits := drawVisits scan
  obtain ⟨kt,vt,u,w,rfl,left,right,reads⟩ := children visits.left visits.right
  cases n with
  | zero => rw [tr.eq_def] at left; contradiction
  | succ n => exact mapsChild left right (scannedPicks visits reads)

/-- The map operand checks as one set expression. The translator visits
its two arguments separately and may revisit the right argument. -/
def AnyInputs (rs : BodyLimits.RequestRoots st) (l d : Nat) (start : St)
    (whole : List SBinder) (budget : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) : Prop :=
  ∀ s z a r p dom pos rest n Δ c,
    LocalBinders rs d start whole budget Δ cx s a (.mk p dom pos :: rest) (n+1) Φ Δ c →
    AnyPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest) →
    (bindersFrom d false a [.mk p dom pos]).run s = .ok (r,z) →
    match mapsBinder (.mk p dom pos) with
    | none => BinderInputs l d n Φ Δ (BodyStmt.scanCx cx) c c s z p dom
    | some (name,keys,vals) =>
      ∀ e t b m i v, dom = .in_ e → d = i+1 →
        (Check.exprAt i e none).run s = .ok (v,b) → v.ty = .set t →
        (Check.notePat p.sp t).run b = .ok ((),m) →
        (Check.bind name t).run m = .ok ((),z) →
        BodyLimits.Scanned l (BodyStmt.scanCx cx) n (.value keys) →
        BodyLimits.Scanned l (BodyStmt.scanCx cx) n (.value vals) →
        ∀ j raw last left mid right x y, DrawCheck i s e none v b keys vals j raw last left mid right x y →
          BodyStmt.TypeWrite.Survives (BodyStmt.scanCx cx) mid keys.sp ∧
          BodyStmt.TypeWrite.Survives (BodyStmt.scanCx cx) last vals.sp ∧
          ∀ kt vt, Front.lay c.st Front.layDepth t = some (.map kt vt) →
            Front.lay c.st Front.layDepth x = some kt → Front.lay c.st Front.layDepth y = some vt →
            ∃ (u : Tm Φ Δ (.set kt)) (w : Tm Φ Δ (.set vt)),
              tr n Φ Δ c keys = .ok ⟨.set kt,u⟩ ∧ tr n Φ Δ c vals = .ok ⟨.set vt,w⟩ ∧
              PickInputs l n Φ Δ (BodyStmt.scanCx cx) c vt keys vals u

variable {body : _root_.Surface.AnyBody}

theorem scannedAnyChildren {start : St}
    (parent : cx.st = st)
    (scan : BodyLimits.Scanned (l+1) (BodyStmt.scanCx cx) (budget+2)
      (.action (.mk (.any whole body) sp)))
    (children : AnyInputs rs l d start whole budget Φ Γ cx) :
    AnyChildren rs d start whole budget Φ Γ cx := by
  intro s z a r p dom pos rest n Δ c here path head
  specialize children s z a r p dom pos rest n Δ c here path head
  obtain ⟨prior,eq,_,cost⟩ := here.prefixRun
  have entry := anyEntries (n := budget+1) scan (.mk p dom pos,prior.length) (by
    rw [eq,List.zipIdx_append,List.zipIdx_cons,Nat.zero_add]
    exact List.mem_append_right _ (.head _))
  change AnyEntry l _ (budget+1-prior.length) (.mk p dom pos) at entry
  rw [show budget+1-prior.length = n+2 by omega] at entry
  cases hit : mapsBinder (.mk p dom pos) with
  | none =>
    rw [hit] at children
    obtain ⟨_,_,same,run,child⟩ := entry.2 (by
      rintro ⟨keys,vals,shape⟩
      obtain ⟨_,yes⟩ := choiceDispatch.mp shape
      rw [hit] at yes
      contradiction)
    exact scannedAnyOrdinary parent here path head same run child children
  | some args =>
    obtain ⟨name,keys,vals⟩ := args
    rw [hit] at children
    have shape := choiceDispatch.mpr ⟨name,hit⟩
    have visits : PickVisits l (BodyStmt.scanCx cx) (n+1) keys vals :=
      entry.1 keys vals shape
    obtain ⟨id,pathSp,pat,e,rfl,rfl,rfl⟩ := mapName hit
    obtain ⟨t,b,m,checked,note,write,_⟩ := nameRun head
    obtain ⟨i,v,depth,operand,ty⟩ := domainValue checked
    have maps : BodyStmt.Maps e keys vals := by
      cases shape with
      | draw _ source => exact source
    obtain ⟨j,raw,last,leftArg,mid,rightArg,x,y,draw⟩ := drawCheck maps operand
    have frame := checkDomainFrame here.frame checked
    obtain ⟨keyWrite,valueWrite,terms⟩ :=
      children e t b m i v rfl depth operand ty note write visits.left visits.right
        j raw last leftArg mid rightArg x y draw
    obtain ⟨τ,layout⟩ := draw.domainLayout ty here.frame.recording visits.left visits.right
      keyWrite valueWrite
    change Front.lay cx.st Front.layDepth t = some τ at layout
    rw [parent,← here.sameState] at layout
    obtain ⟨kt,vt,rfl,kl,vl⟩ := draw.layouts ty layout
    obtain ⟨u,w,left,right,reads⟩ := terms kt vt layout kl vl
    exact ⟨kt,vt,u,w,left,right,scannedPicks visits reads,
      fun keep => (afterNote frame note).afterChoice path.separate keep write layout⟩

/-- trAny installs names and temporaries without changing the caller
used by the scan. Unlike trQuant, it keeps the same function prefix. -/
theorem AnyPrefix.scanContext {bs Δ}
    (path : AnyPrefix Φ Γ cx whole budget n Δ c bs) :
    BodyStmt.scanCx c = BodyStmt.scanCx cx := by
  induction path with
  | start => rfl
  | maps _ _ _ _ _ _ ih => exact ih
  | ordinary _ _ _ bind _ _ ih =>
    unfold BodyStmt.scanCx
    rw [bindCaller bind]
    exact ih

/-- stepBranchAt enters a block directly. Every other branch consumes
one more level before checking the step, including an if chain. -/
def ArmChildren (Γ : TyEnv) (cx : Cx) (alg : Alg Φ F) (out : Out Φ F)
    (state : Check.Ty) (τ : Ty) (d l n : Nat) (s z : St) (e : SExpr) : Prop :=
  match e.k with
  | .if_ .. => BodyStmt.ChainChildren Γ cx alg out state τ (d-2) z n l s e
  | _ => BodyStmt.LeafChildren Γ cx alg out state τ (BodyStmt.branchDepth d e) l n s z e

theorem armReturn {e : SExpr}
    (run : (Check.stepBranchAt (d+1) e state).run s = .ok ((),z))
    (scan : BodyLimits.Scanned l (BodyStmt.scanCx cx) n (.action e))
    (handles : BodyStmt.Handles Φ τ F alg out)
    (children : ArmChildren Γ cx alg out state τ (d+1) l n s z e) :
    ∃ a, trA n Φ Γ cx F alg out e = .ok a := by
  have step : (Check.stepAt (BodyStmt.branchDepth (d+1) e) e state).run s = .ok ((),z) := by
    rw [Check.stepBranchAt.eq_def] at run
    dsimp only at run
    unfold BodyStmt.branchDepth
    split at run
    · rename_i block eq
      rw [eq,Check.stepAt.eq_def]
      simp only [eq]
      exact run
    · rename_i other
      split
      · rename_i eq
        exact False.elim (other _ eq)
      · exact run
  obtain ⟨kind,pos⟩ := e
  simp only [ArmChildren,_root_.Surface.Expr.k] at children
  split at children
  · rename_i test yes no
    change (Check.stepAt d (.mk (.if_ test yes no) pos) state).run s = .ok ((),z) at step
    cases d with
    | zero => rw [Check.stepAt.eq_1] at step; contradiction
    | succ d => exact BodyStmt.actionChain step handles n l scan children
  · exact BodyStmt.actionLeaf step scan handles children

/-- The body is checked in the final binder scope. For repeated arms the
prefix and suffix runs identify the particular visit in that scope. -/
def AnyBodyInputs (rs : BodyLimits.RequestRoots st) (d : Nat) (state : Check.Ty)
    (before after : St) (whole : List SBinder) (body : _root_.Surface.AnyBody)
    (budget : Nat) (Γ : TyEnv) (cx : Cx) (alg : Alg Φ F) (out : Out Φ F) : Prop :=
  ∀ s a m z, Check.enter.run before = .ok ((),s) →
    (Check.bindersAt (d+1) whole false).run s = .ok (a,m) →
    Check.leave.run z = .ok ((),after) →
    ∀ σ, Front.lay st Front.layDepth state = some σ → BodyStmt.Handles Φ σ F alg out →
    ∀ n Δ c, LocalBinders rs d s whole budget Δ cx m a [] n Φ Δ c →
    AnyPrefix Φ Γ cx whole budget n Δ c [] →
    match (generalizing := false) body with
    | .block (.mk xs e pos) =>
      (Check.stepBlockAt (d+1) (.mk xs e pos) state).run m = .ok ((),z) →
      BodyLimits.Scanned 999 (BodyStmt.scanCx c) n (.block true (.mk xs e pos)) →
      ∃ a, trBlockA n Φ Δ c F alg out xs e = .ok a
    | .arms es => ∀ u v e rest, ArmPrefix (d+1) state m es u (e :: rest) →
      (Check.stepBranchAt (d+1) e state).run u = .ok ((),v) →
      (branches (d+1) state rest).run v = .ok ((),z) →
      BodyLimits.SpanInjective st → BodyLimits.Declaration.Distinct st →
      BodyLimits.Scanned 999 (BodyStmt.scanCx c) n (.action e) →
      ArmChildren Δ c alg out state σ (d+1) 999 n u v e

/-- The statement tail pays for action dispatch and the last call to
trAny. Its residual allowance is shared by the alternative branches. -/
theorem scannedAny
    (selected : BodyLimits.roots st = .ok rs)
    (here : BodyStmt.ActionReached rs (d+2) state before [] (.mk (.any whole body) sp)
      after k Γ cx alg out)
    (children : ∀ s, Check.enter.run before = .ok ((),s) →
      AnyInputs rs 999 d s whole (k-2) Φ Γ cx)
    (finish : AnyBodyInputs rs d state before after whole body (k-2) Γ cx alg out) :
    BodyStmt.TailChildren Γ cx alg out state τ (d+1) k before after
      (.mk (.any whole body) sp) := by
  intro _ scan
  obtain ⟨room,visits⟩ := armScans (d := 999) scan
  obtain ⟨budget,rfl⟩ : ∃ budget, k = budget+2 := ⟨k-2,by omega⟩
  obtain ⟨s,a,m,z,enter,run,checked,leave⟩ := anyVisit selected here
  obtain ⟨σ,layout,handles⟩ := here.continuation
  have initial := LocalBinders.enter (d := d) (budget := budget) (whole := whole)
    (Φ := Φ) selected here.site.scan here.site.frame here.site.finalState
    (by simp [(stmtCaller here.site.path).2]) (by omega) enter
  have inputs := scannedAnyChildren (l := 999) (budget := budget) here.site.finalState scan
    (children s enter)
  refine anyBinders (b := body) (state := state) (alg := alg) (out := out)
    run initial here.site.path.separate inputs checked ?_
  intro n Δ c suffix path
  specialize finish s a m z enter run leave σ layout handles n Δ c suffix path
  obtain ⟨prior,eq,_,cost⟩ := suffix.prefixRun
  rw [eq,List.append_nil,show budget+2-2-prior.length = n by omega] at visits
  rw [← path.scanContext] at visits
  cases body with
  | block block =>
    obtain ⟨xs,e,pos⟩ := block
    exact fun checked => finish checked visits
  | arms es =>
    intro u v e rest earlierRun head remaining injective distinct
    have seen := visits e (by
      obtain ⟨earlier,split,_⟩ := earlierRun
      rw [split]
      exact List.mem_append_right _ (.head _))
    exact armReturn head seen handles
      (finish u v e rest earlierRun head remaining injective distinct seen)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
