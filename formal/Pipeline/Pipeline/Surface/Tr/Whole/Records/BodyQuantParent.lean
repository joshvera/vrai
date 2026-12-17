import Pipeline.Surface.Tr.Whole.Records.BodyQuantLookup
import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinders
import Pipeline.Surface.Tr.Whole.Records.BodyStmtTuple

/-! F0019, #440. Derive the Boolean quantifier cases from the parent
visit, the domain scan and the ordered checker writes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyStmt (TupleTargets Separate Frame)
open BodyStmt.TupleLet (Input)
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
theorem tupleBinding {a : Cx} (frame : Frame b Γ c)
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
  have input : Input c.deeper x τ b Δ c.locals :=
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
  have scope : Frame z (BodyStmt.letEnv ls Δ) next := by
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

private theorem bindUnit {x : Var} {ls : List (PLet Φ)}
    (ok : bindPat n c p t τ = .ok (x,ls,cx)) : cx.unit = c.unit := by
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

theorem QuantPrefix.unit {bs whole budget} {Δ : TyEnv}
    (path : QuantPrefix Φ Γ cx whole budget n Δ c bs) : c.unit = cx.unit := by
  induction path with
  | start => rfl
  | step _ _ bind _ ih =>
    rw [bindUnit bind,← ih]
    unfold Cx.quantScope
    split <;> rfl

theorem domainValue {e : SExpr}
    (run : (checkDomain d (.in_ e)).run s = .ok (t,b)) :
    ∃ i v, d = i+1 ∧ (Check.exprAt i e none).run s = .ok (v,b) ∧ v.ty = .set t := by
  change (Check.valueDomainAt d e none false).run s = _ at run
  cases d with
  | zero => rw [Check.valueDomainAt.eq_def] at run; contradiction
  | succ i =>
    rw [Check.valueDomainAt.eq_def] at run
    obtain ⟨v,u,child,rest⟩ := bindRun run
    cases eq : v.ty <;> simp only [eq,Bool.false_eq_true,↓reduceIte] at rest
    all_goals try solve | obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    cases rest
    exact ⟨_,_,rfl,child,eq⟩

private theorem afterNote (frame : Frame b Γ c)
    (note : (Check.notePat sp t).run b = .ok ((),m)) : Frame m Γ c := by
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

private theorem blockPositive (scan : BodyLimits.Scanned l cx n (.block false block)) : 0 < n := by
  cases n with
  | succ => omega
  | zero => cases block; cases l <;> contradiction

/-- Domain translation is requested only for the checked operand.
Bool is supplied directly using the allowance left for the body. -/
def DomainIH (l d n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx c : Cx) (s b : St)
    (dom : _root_.Surface.Domain) (t : Check.Ty) : Prop :=
  ∀ σ, Front.lay c.st Front.layDepth t = some σ →
    match dom with
    | .in_ e => ∀ i v, d = i+1 → (Check.exprAt i e none).run s = .ok (v,b) →
        v.ty = .set t → BodyLimits.Scanned l cx n (.value e) →
        ∃ a, tr n Φ Γ c e = .ok ⟨.set σ,a⟩
    | .type _ => t ≠ .bool → ∃ a, typeDom n Φ Γ c t = .ok ⟨.set σ,a⟩

/-- Both prefixes are required. A domain may depend on an earlier
binder. Its post-frame is the one that receives the pattern write. -/
def QuantChildren (rs : BodyLimits.RequestRoots st) (l d : Nat) (start : St)
    (whole : List SBinder) (budget : Nat) (Γ : TyEnv) (cx : Cx) (Φ : FnTyEnv) : Prop :=
  ∀ s m a r p dom pos rest n Δ c,
    LocalBinders rs d start whole budget Δ cx s a (.mk p dom pos :: rest) (n+1) Φ Δ c →
    QuantPrefix Φ Γ cx whole budget (n+1) Δ c (.mk p dom pos :: rest) →
    (bindersFrom d false a [.mk p dom pos]).run s = .ok (r,m) →
    ∀ t b u, (checkDomain d dom).run s = .ok (t,b) →
    (Check.notePat p.sp t).run b = .ok ((),u) → BinderWrite d t u m p →
    Frame b Δ c ∧ PatternHistory u c p.sp ∧ DomainIH l d n Φ Δ cx c s b dom t ∧
    (∀ ps sp, p = .mk (.tuple ps) sp →
      TupleTargets (c.quantScope p) ∧ (c.quantScope p).temp "b" ∉ (c.quantScope p).live)

theorem scannedChildren
    (parent : cx.st = st) (scan : BooleanScan cx (budget+2) l whole block)
    (children : QuantChildren rs l d s whole budget Γ cx Φ) :
    BinderChildren rs d s whole budget Γ cx Φ := by
  intro start finish acc result p dom pos rest n Δ c here path head
  obtain ⟨t,b,u,checked,note,write⟩ := binderWrite head
  obtain ⟨post,hist,domain,slots⟩ := children _ _ _ _ _ _ _ _ _ _ _ here path head
    t b u checked note write
  have frame := afterNote post note
  obtain ⟨a,visit,done,same,entries,child⟩ := scan.entries
  obtain ⟨prior,eq,_,cost⟩ := here.prefixRun
  rw [eq] at entries
  have site := scanAtPrefix (mode := .set) (fuel := budget) rfl entries cost
  have state : c.st = a.st := here.sameState.trans (parent.symm.trans (congrArg Cx.st same.symm))
  have home : c.unit = a.unit := path.unit.trans (congrArg Cx.unit same.symm)
  have key : c.key = a.key := here.owner.trans (congrArg Cx.key same.symm)
  obtain ⟨read,⟨σ,layout⟩,pattern⟩ := site.checked state home key note
    frame.recording frame.unit frame.owner hist
  refine ⟨t,σ,⟨read,?_⟩,?_⟩
  · specialize domain σ layout
    cases dom with
    | in_ e =>
      obtain ⟨i,v,depth,expr,set⟩ := domainValue checked
      exact domain i v depth expr set (child n e (site.2.2.2 e rfl))
    | type te =>
      by_cases typed : t = .bool
      · subst t
        change some Ty.bool = some σ at layout
        cases layout
        have room := blockPositive scan.body
        rw [eq,List.length_append,List.length_cons] at room
        obtain ⟨j,h⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
        subst n
        exact ⟨_,boolDomain⟩
      · exact domain typed
  · cases write with
    | name write => exact quantNameBinding frame write layout
    | @tuple u ps sp write parts =>
      obtain ⟨targets,free⟩ := slots ps sp rfl
      have scope : Frame _ Δ (c.quantScope (.mk (.tuple ps) sp)) :=
        ⟨frame.unit,frame.owner,frame.active,frame.recording,frame.scope.receiver,frame.scope.visible⟩
      exact (tupleBinding (Φ := Φ) scope (tupleSeparate c) targets free write parts
        layout (pattern rfl) (Nat.le_refl _)).1

/-- Invert the selected visit and its successful scan together. The
body hypothesis sees exactly the checked block and the final prefix.
There is no additional assumption on list length or pattern lookup. -/
theorem scannedBoolean {before after : St} {w : Option Check.Ty} {raw v : V}
    {ss : List SStmt} {tail : SExpr} (all : Bool)
    (here : BodyExpr.ExprReached rs (d+2) before
      (.mk (.quant (if all then .all else .exists_) whole (.mk ss tail pos)) sp)
      w raw after v z (budget+2) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (scan : BodyLimits.Scanned (l+1) cx (budget+2) (.value (.mk
      (.quant (if all then .all else .exists_) whole (.mk ss tail pos)) sp)))
    (active : cx.active = [cx.key])
    (recursive : ∀ x a r, (x,a,r) ∈ cx.recs → Φ x = some (a,r))
    (children : ∀ s, Check.enter.run before = .ok ((),s) →
      QuantChildren rs l d s whole budget Γ cx Φ)
    (body : ∀ s result m a u, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) whole false).run s = .ok (result,m) →
      (Check.blockAt (d+1) (.mk ss tail pos) (some .bool)).run m = .ok (a,u) →
      ∀ n Δ c, LocalBinders rs d s whole budget Δ cx m result [] n Φ Δ c →
      QuantPrefix Φ Γ cx whole budget n Δ c [] →
      BodyLimits.Scanned l cx (n-1) (.block false (.mk ss tail pos)) →
      ∃ t, trBlockAt n Φ Δ c .bool ss tail = .ok t) :
    BodyExpr.Ready (budget+2) Φ Γ cx
      (.mk (.quant (if all then .all else .exists_) whole (.mk ss tail pos)) sp) τ := by
  have visited := booleanScan all plain scan
  have room := visited.room
  refine boolean all here plain active (by omega) recursive
    (fun s entry => scannedChildren here.finalState visited (children s entry)) ?_
  intro s result m a u entry binders checked n Δ c suffix path
  apply body s result m a u entry binders checked n Δ c suffix path
  obtain ⟨prior,eq,_,cost⟩ := suffix.prefixRun
  have final := visited.body
  rw [eq,List.append_nil,show budget+2-1-prior.length-2 = n-1 by omega] at final
  exact final

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
