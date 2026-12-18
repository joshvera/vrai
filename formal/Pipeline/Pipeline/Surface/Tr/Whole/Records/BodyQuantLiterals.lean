import Pipeline.Surface.Tr.Whole.Records.BodyQuantKeys
import Pipeline.Surface.Tr.Whole.Records.BodyQuantLookup
import Pipeline.Surface.Tr.Whole.Records.BodyQuantValues

/-! F0019, #440. Recover literal operands from their checker iterations
and match those occurrences with the scanner's indexed allowances. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {d n l : Nat} {sp : Span} {w : Option Check.Ty}
  {before after z : St} {raw v : V} {pairs : List (SExpr × SExpr)} {xs : List SExpr}

private theorem splitIndex {α : Type} {xs : List α} {i : Nat} {x : α}
    (hit : xs[i]? = some x) : ∃ pre rest, xs = pre ++ x :: rest ∧ pre.length = i := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons y ys ih =>
    cases i with
    | zero =>
      simp at hit
      subst y
      exact ⟨[],ys,rfl,rfl⟩
    | succ j =>
      obtain ⟨pre,rest,eq,len⟩ := ih (i := j) hit
      exact ⟨y :: pre,rest,by simp [eq],by simp [len]⟩

private theorem siblingLayouts (st : St) (n : Nat) :
    (∀ t, Front.lay st n (Check.siblingTy t) = Front.lay st n t) ∧
    (∀ ts, Front.layAll st n (ts.map Check.siblingTy) = Front.layAll st n ts) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨one,many⟩ := ih
    constructor
    · intro t
      rw [Check.siblingTy.eq_def]
      split <;> first | rfl | simp only [Front.lay,one,many]
    · intro ts
      cases ts with
      | nil => rfl
      | cons t ts => rw [List.map_cons,Front.layAll,Front.layAll,one,many]

/-- Sibling widening only changes Nat leaves, even inside tuple
components. Joining keeps the layout at the original fuel. -/
theorem joinLayout (st : St) (n : Nat) (t : Check.Ty) (ts : List Check.Ty) :
    Front.lay st n (Check.joinSiblings t ts) = Front.lay st n t := by
  unfold Check.joinSiblings
  split
  · rfl
  · exact (siblingLayouts st n).1 t

abbrev PairHistory := Option Check.Ty × Option Check.Ty × List (V × V)

def firstPair (w : Option Check.Ty) : PairHistory :=
  ((mapWants w).1,(mapWants w).2,[])

def advancePair (a : PairHistory) (k v : V) : PairHistory :=
  (a.1.orElse fun _ => some (Check.siblingTy k.ty),
   a.2.1.orElse fun _ => some (Check.siblingTy v.ty),a.2.2 ++ [(k,v)])

def pairLoop (d : Nat) (xs : List (SExpr × SExpr)) (a : PairHistory) : Check.M PairHistory :=
  forIn xs a fun p h => do
    let k ← Check.exprAt d p.1 h.1
    let v ← Check.exprAt d p.2 h.2.1
    return .yield (advancePair h k v)

theorem mapPairsRun
    (run : (Check.exprBodyAt (d+1) (.mk (.map pairs) sp) w).run before = .ok (raw,after)) :
    ∃ a b r, raw.ty = .map a b ∧
      (pairLoop d pairs (firstPair w)).run before = .ok (r,after) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨res,s,loop,last⟩ := bindRun run
  split at last
  · cases last
    exact ⟨_,_,res,rfl,loop⟩
  · split at last
    · cases last
      exact ⟨_,_,res,rfl,loop⟩
    · contradiction

private theorem pairCons {x y : SExpr} {a r : PairHistory} :
    (pairLoop d ((x,y)::pairs) a).run before = .ok (r,after) ↔
    ∃ k m v u, (Check.exprAt d x a.1).run before = .ok (k,m) ∧
      (Check.exprAt d y a.2.1).run m = .ok (v,u) ∧
      (pairLoop d pairs (advancePair a k v)).run u = .ok (r,after) := by
  simp only [pairLoop,List.forIn_cons,bind_assoc,pure_bind]
  constructor
  · intro run
    obtain ⟨k,m,left,rest⟩ := bindRun run
    obtain ⟨v,u,right,done⟩ := bindRun rest
    exact ⟨k,m,v,u,left,right,done⟩
  · rintro ⟨k,m,v,u,left,right,done⟩
    simp only [StateT.run_bind,left,right,BodyHistory.okBind]
    exact done

private theorem pairTargets {a r : PairHistory} {kt vt : Check.Ty}
    (loop : (pairLoop d pairs a).run before = .ok (r,after))
    (ks : a.1 = some kt) (vs : a.2.1 = some vt) :
    r.1 = some kt ∧ r.2.1 = some vt ∧ ∃ tail, r.2.2 = a.2.2 ++ tail := by
  induction pairs generalizing a before with
  | nil => cases loop; exact ⟨ks,vs,[],by simp⟩
  | cons pair pairs ih =>
    obtain ⟨x,y⟩ := pair
    obtain ⟨k,_,v,_,_,_,rest⟩ := pairCons.mp loop
    obtain ⟨kt',vt',tail,out⟩ := ih rest (by simp [advancePair,ks]) (by simp [advancePair,vs])
    exact ⟨kt',vt',(k,v)::tail,by simp [out,advancePair]⟩

private theorem firstTargets {r : PairHistory} {x y : V}
    (loop : (pairLoop d pairs (firstPair none)).run before = .ok (r,after))
    (head : r.2.2.head? = some (x,y)) :
    r.1 = some (Check.siblingTy x.ty) ∧ r.2.1 = some (Check.siblingTy y.ty) := by
  cases pairs with
  | nil => cases loop; contradiction
  | cons pair pairs =>
    obtain ⟨l,r⟩ := pair
    obtain ⟨k,_,v,_,_,_,rest⟩ := pairCons.mp loop
    obtain ⟨keys,values,tail,eq⟩ := pairTargets (kt := Check.siblingTy k.ty)
      (vt := Check.siblingTy v.ty) rest rfl rfl
    rw [eq] at head
    change some (k,v) = some (x,y) at head
    cases head
    exact ⟨keys,values⟩

/-- The returned key and value types can each be more precise than the
loop expectation. Their layouts agree independently. -/
theorem mapResultLayout {r : PairHistory} {a b : Check.Ty}
    (run : (Check.exprBodyAt (d+1) (.mk (.map pairs) sp) w).run before = .ok (raw,after))
    (loop : (pairLoop d pairs (firstPair w)).run before = .ok (r,after))
    (shape : raw.ty = .map a b) (st : St) (n : Nat) :
    r.1.bind (Front.lay st n) = Front.lay st n a ∧
    r.2.1.bind (Front.lay st n) = Front.lay st n b := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨res,s,actual,last⟩ := bindRun run
  change (pairLoop d pairs (firstPair w)).run before = .ok (res,s) at actual
  rw [loop] at actual
  cases actual
  split at last
  · rename_i k v head
    obtain ⟨ks,vs⟩ := firstTargets loop head
    cases last
    cases shape
    simp [ks,vs,joinLayout,(siblingLayouts st n).1]
  · split at last
    · rename_i k v ks vs
      cases last
      cases shape
      simp [ks,vs]
    · contradiction

private theorem operandTarget {x : SExpr}
    (run : (Check.exprAt d x w).run before = .ok (v,after)) (st : St) (n : Nat) :
    ∃ t, (w.orElse fun _ => some (Check.siblingTy v.ty)) = some t ∧
      Front.lay st n v.ty = Front.lay st n t := by
  cases w with
  | none => exact ⟨_,rfl,((siblingLayouts st n).1 _).symm⟩
  | some t =>
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
    exact ⟨t,rfl,trace.expectedLayout⟩

/-- Starting with this pair, the expectations are fixed on both sides.
Use the actual suffix to connect the two checked results to the final
loop state, even when this is the first pair. -/
theorem pairLayouts {x y : SExpr} {s m u : St} {k : V} {h r : PairHistory}
    (left : (Check.exprAt d x h.1).run s = .ok (k,m))
    (right : (Check.exprAt d y h.2.1).run m = .ok (v,u))
    (last : (pairLoop d pairs (advancePair h k v)).run u = .ok (r,after))
    (st : St) (n : Nat) :
    Front.lay st n k.ty = r.1.bind (Front.lay st n) ∧
    Front.lay st n v.ty = r.2.1.bind (Front.lay st n) := by
  obtain ⟨a,ks,key⟩ := operandTarget left st n
  obtain ⟨b,vs,value⟩ := operandTarget right st n
  obtain ⟨kt,vt,_⟩ := pairTargets last ks vs
  rw [kt,vt]
  exact ⟨key,value⟩

/-- Keep the actual expectations and both intermediate states, even
when an identical pair was already checked at a different index. -/
theorem pairVisit {x y : SExpr} {a r : PairHistory}
    (pre rest : List (SExpr × SExpr))
    (run : (pairLoop d (pre ++ (x,y)::rest) a).run before = .ok (r,after)) :
    ∃ h b k m v u, (pairLoop d pre a).run before = .ok (h,b) ∧
      (Check.exprAt d x h.1).run b = .ok (k,m) ∧
      (Check.exprAt d y h.2.1).run m = .ok (v,u) ∧
      (pairLoop d rest (advancePair h k v)).run u = .ok (r,after) := by
  induction pre generalizing a before with
  | nil => exact ⟨a,before,by
      obtain ⟨k,m,v,u,left,right,last⟩ := pairCons.mp run
      exact ⟨k,m,v,u,rfl,left,right,last⟩⟩
  | cons pair pre ih =>
    obtain ⟨l,r⟩ := pair
    obtain ⟨t,b,p,u,left,right,tail⟩ := pairCons.mp run
    obtain ⟨h,s,k,m,v,endPair,prior,checked⟩ := ih tail
    exact ⟨h,s,k,m,v,endPair,pairCons.mpr ⟨t,b,p,u,left,right,prior⟩,checked⟩

variable {st : St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv} {Γ : TyEnv}
  {cx : Cx} {τ : Ty}

open BodyLimits (Scanned AtTypeScan)

/-- A nonnegative literal can narrow to Nat by changing the type slot
alone. A computed value meeting Nat takes the other branch. -/
def NoDestination (r : V) (w : Option Check.Ty) : Prop :=
  ∀ t, w = some t → Check.needsCoerce r.ty t = false ∨
    (Check.narrowsToNat r.ty t && (r.lit.map fun n => decide (n ≥ 0)).getD false) = true

set_option maxHeartbeats 1000000 in
private theorem innerWants {x : SExpr}
    (body : (Check.exprBodyAt d x w).run before = .ok (raw,after))
    (inner : (Check.exprInnerAt (d+1) x w).run before = .ok (raw,z)) :
    z.wantAt = after.wantAt ∧ z.monoWant = after.monoWant := by
  rw [Check.exprInnerAt,StateT.run_bind,body,BodyHistory.okBind] at inner
  cases active : after.record <;> cases mono : after.inMono <;> cases syn : after.synthetic
  all_goals
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,active,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at inner
      | split at inner
      | cases inner
    all_goals exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
/-- The body can itself write coercions. Only the two steps between
its post-state and the end of this visit are neutral here. -/
theorem destinationTables {x : SExpr} (visit : BodyExpr.Trace d before x w raw after v z)
    (neutral : NoDestination raw w) :
    z.wantAt = after.wantAt ∧ z.monoWant = after.monoWant := by
  obtain ⟨m,inner,meet,_⟩ := visit.continuation
  have keep := innerWants visit.body inner
  cases w with
  | none => cases meet; exact keep
  | some t =>
    have ok := visit.accepts t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at meet
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at meet
    split at meet <;> split at meet <;> (try split at meet)
    all_goals try solve | cases meet
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun meet
      cases get
      clear meet
      have h := neutral t rfl
      repeat' first | cases final | split at final
    all_goals try exact keep
    all_goals
      rcases h with no | lit
      · have yes : Check.needsCoerce raw.ty t = true := by assumption
        rw [no] at yes
        contradiction
      · contradiction

/-- Read both the instance table and its ordinary fallback at the
actual unit. No claim about a sibling's writes follows from a type
recording at this span. -/
theorem noCoercion {x : SExpr} (visit : BodyExpr.Trace d before x w raw after v z)
    (neutral : NoDestination raw w)
    (early : ({ cx with st := after } : Cx).wantAtRec cx.unit x.sp = none) :
    ({ cx with st := z } : Cx).wantAtRec cx.unit x.sp = none := by
  obtain ⟨ordinary,instanceEq⟩ := destinationTables visit neutral
  simpa only [Cx.wantAtRec,ordinary,instanceEq] using early

/-- These leaves check without visiting another expression. -/
inductive Atomic : SExpr → Prop where
  | boolean {q pos} : Atomic (.mk (.bool q) pos)
  | integer {i pos} : Atomic (.mk (.int i) pos)

/-- A literal tree with a condition on each expression span. Integer
and Boolean leaves may occur at any depth in either collection. -/
inductive LiteralTree (plain : Span → Prop) : SExpr → Prop where
  | atom {e} : Atomic e → plain e.sp → LiteralTree plain e
  | set {xs pos} : plain pos → (∀ x ∈ xs, LiteralTree plain x) →
      LiteralTree plain (.mk (.set xs) pos)
  | map {pairs pos} : plain pos → (∀ p ∈ pairs, LiteralTree plain p.1) →
      (∀ p ∈ pairs, LiteralTree plain p.2) → LiteralTree plain (.mk (.map pairs) pos)

private theorem intNeutral {i : Int} {m : St}
    (trace : BodyExpr.Trace (d+1) before (.mk (.int i) sp) w raw m v after) :
    m = before ∧ NoDestination raw w := by
  have body := trace.body
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  obtain ⟨opt,a,hit,rest⟩ := bindRun body
  unfold Check.bvWant at hit
  split at hit
  · split at hit
    · cases hit
      cases rest
      refine ⟨rfl,?_⟩
      intro t eq
      cases eq
      left
      rw [Check.needsCoerce.eq_def]
      simp
    · obtain ⟨_,_,_,bad⟩ := bindRun hit
      obtain ⟨_,_,failed,_⟩ := bindRun bad
      contradiction
  · cases hit
    cases rest
    refine ⟨rfl,?_⟩
    intro t eq
    by_cases nat : t = .nat
    · subst t w
      right
      have positive : 0 ≤ i := by
        by_cases lt : i < 0
        · obtain ⟨_,_,meet,_⟩ := trace.continuation
          simp only [Check.expectedV,Check.V.negative,lt,↓reduceIte,_root_.Surface.Expr.k] at meet
          contradiction
        · omega
      simp [Check.narrowsToNat,positive]
    · left
      cases t <;> first | rfl | contradiction

private theorem literalVisit {x : SExpr}
    (run : (Check.exprAt d x w).run before = .ok (v,after)) :
    ∃ j r m, BodyExpr.Trace (j+1) before x w r m v after := by
  obtain ⟨j,r,m,_,visit⟩ := BodyExpr.traceExpr run
  cases j with
  | zero =>
    have bad := visit.body
    rw [Check.exprBodyAt] at bad
    contradiction
  | succ j => exact ⟨j,r,m,visit⟩

/-- At an integer or Boolean leaf the entire visit preserves both
coercion tables, including literal narrowing and fixed-width checks. -/
theorem atomicTables {x : SExpr} (leaf : Atomic x)
    (run : (Check.exprAt d x w).run before = .ok (v,after)) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  obtain ⟨j,r,m,trace⟩ := literalVisit run
  have body := trace.body
  cases leaf with
  | boolean =>
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    cases body
    apply destinationTables trace
    intro t _
    left
    cases t <;> rfl
  | integer =>
    obtain ⟨rfl,neutral⟩ := intNeutral trace
    exact destinationTables trace neutral

private abbrev PreservesWants (x : SExpr) : Prop :=
  ∀ {d : Nat} {w : Option Check.Ty} {before after : St} {v : V},
    (Check.exprAt d x w).run before = .ok (v,after) →
      after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant

private theorem pairTablesOf {a r : PairHistory}
    (keys : ∀ p ∈ pairs, PreservesWants p.1)
    (values : ∀ p ∈ pairs, PreservesWants p.2)
    (run : (pairLoop d pairs a).run before = .ok (r,after)) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  induction pairs generalizing a before with
  | nil => cases run; exact ⟨rfl,rfl⟩
  | cons p pairs ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨k,m,v,u,key,value,rest⟩ := pairCons.mp run
    obtain ⟨k1,k2⟩ := keys (x,y) (by simp) key
    obtain ⟨v1,v2⟩ := values (x,y) (by simp) value
    obtain ⟨r1,r2⟩ := ih (fun p h => keys p (List.mem_cons_of_mem _ h))
      (fun p h => values p (List.mem_cons_of_mem _ h)) rest
    exact ⟨r1.trans (v1.trans k1),r2.trans (v2.trans k2)⟩

/-- The exact map prefix may infer different expectations at each
index. No expectation at an atomic key or value changes either
coercion table, even if two entries share their spelling. -/
theorem pairTables {a r : PairHistory}
    (atoms : ∀ p ∈ pairs, Atomic p.1 ∧ Atomic p.2)
    (run : (pairLoop d pairs a).run before = .ok (r,after)) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  exact pairTablesOf (fun p mem => atomicTables (atoms p mem).1)
    (fun p mem => atomicTables (atoms p mem).2) run

/-- A recursive operand is checked at this exact position, including
the state that will be read for its type. A direct integer at bit
width needs no recursive visit. -/
structure LiteralOperand (d l k : Nat) (cx : Cx) (before : St) (x : SExpr)
    (w : Option Check.Ty) (v : V) (after : St) (τ : Ty) : Prop where
  checked : (Check.exprAt d x w).run before = .ok (v,after)
  recording : before.record = true
  layout : Front.lay cx.st Front.layDepth v.ty = some τ
  scan : AtTypeScan l cx k x

/-- The three fields used by literal type, width and destination
reads. A shadowing quantifier may change the generated function
name while retaining exactly this source. -/
def literalSource (c : Cx) := (c.st,c.unit,c.key)

theorem literalReads {c cx : Cx} (scope : literalSource c = literalSource cx) (pos : Span) :
    c.tyAt pos = cx.tyAt pos ∧ bvAt c pos = bvAt cx pos ∧
    c.wantAtRec c.unit pos = cx.wantAtRec cx.unit pos := by
  obtain ⟨state,unit,key⟩ := Prod.mk.inj scope |>.imp_right Prod.mk.inj
  simp only [Cx.tyAt,Cx.checkTy,Cx.tyAtRec,Cx.lay,bvAt,Cx.wantAtRec,state,unit,key,and_self]

theorem literalSourceOfCaller {c cx : Cx} (scope : BodyStmt.caller c = BodyStmt.caller cx) :
    literalSource c = literalSource cx := by
  have same := congrArg literalSource scope
  exact same

/-- A collection operand has a recorded layout independently of
the translation environment. Entry temporaries leave the recording
caller unchanged. -/
theorem LiteralOperand.read {k : Nat} {x : SExpr} {c : Cx}
    (op : LiteralOperand d l k cx before x w v after τ)
    (scope : literalSource c = literalSource cx)
    (keep : BodyStmt.TypeWrite.Survives cx after x.sp) : c.tyAt x.sp = .ok τ := by
  obtain ⟨t,hit,ok,_⟩ := BodyStmt.TypeWrite.agreement op.checked op.recording keep
  have layout := (BodyExpr.compatibleLayout ok).trans op.layout
  rw [(literalReads scope x.sp).1]
  simp only [Cx.tyAt,Cx.checkTy,hit,pure,Except.pure,Bind.bind,Except.bind,Cx.lay,layout]

/-- The scanner only skips a value visit for a recorded bit-vector
integer. Other syntax needs no post-state lookup law. -/
theorem LiteralOperand.value {k : Nat} {x : SExpr}
    (op : LiteralOperand d l k cx before x w v after τ)
    (child : ¬ BodyExpr.BVLiteral τ x)
    (keep : Check.untypedLiteral x = true → BodyStmt.TypeWrite.Survives cx after x.sp) :
    Scanned l cx (k-1) (.value x) := by
  have direct : ∀ {sign width}, cx.tyAtRec cx.unit x.sp = some (.bv sign width) →
      Check.untypedLiteral x = true → (∀ s w, BodyExpr.BVLiteral (.bv s w) x) → False := by
    intro sign width ty lit shape
    obtain ⟨a,read,ok,_⟩ := BodyStmt.TypeWrite.agreement op.checked op.recording (keep lit)
    have layout := (BodyExpr.compatibleLayout ok).trans op.layout
    rw [read] at ty
    obtain ⟨_,_,rfl⟩ := BodyExpr.bitsLayout layout (Option.some.inj ty)
    exact child (shape _ _)
  have scan := op.scan
  unfold AtTypeScan at scan
  obtain ⟨_,_,visit⟩ := BodyLimits.splitRun scan
  split at visit
  · rename_i sign width i ty kind
    cases x
    cases kind
    exact False.elim (direct ty rfl fun _ _ => .pos)
  · rename_i sign width i sp ty kind
    cases x
    cases kind
    exact False.elim (direct ty rfl fun _ _ => .neg)
  · exact visit

/-- A nonempty fixed-width set goes straight to its elements. All
other recursive arguments use the value at the smaller allowance. -/
def ChildValue (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty) (x : SExpr) : Prop :=
  match τ,x with
  | .set (.bv s w), .mk (.set (e::es)) _ =>
    ∃ ts, trListAt n Φ Γ c (.bv s w) (e::es) = .ok ts
  | _, _ => ∃ t, tr n Φ Γ c x = .ok ⟨τ,t⟩

/-- For a nonempty fixed-width set, recover the list translation
from the argument half of readiness at precisely this allowance. -/
theorem ChildValue.ofReady {x : SExpr} (ready : BodyExpr.Ready n Φ Γ cx x τ) :
    ChildValue n Φ Γ cx τ x := by
  unfold ChildValue
  split
  · rename_i s w a xs sp
    obtain ⟨t,run⟩ := ready.2
    cases terms : trListAt n Φ Γ cx (.bv s w) (a::xs) with
    | ok ts => exact ⟨ts,rfl⟩
    | error err =>
      simp only [trAt.eq_def,terms,Bind.bind,Except.bind] at run
      contradiction
  · exact ready.1

theorem ChildValue.term {x : SExpr} (value : ChildValue n Φ Γ cx τ x) :
    ∃ a, trAt (n+1) Φ Γ cx τ x = .ok a := by
  simp only [trAt.eq_def]
  split
  · obtain ⟨_,run⟩ := value
    simpa only [trAt.eq_def] using BodyExpr.bvArgument run
  · obtain ⟨_,run⟩ := value
    simpa only [trAt.eq_def] using BodyExpr.bvArgument run
  · rename_i s w es pos
    cases es with
    | nil =>
      obtain ⟨t,hit⟩ := value
      simp [hit,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
    | cons e es =>
      obtain ⟨ts,hit⟩ := value
      simp [hit,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
  · rename_i other
    unfold ChildValue at value
    split at value
    · exact False.elim (other _ _ _ _ rfl rfl)
    · obtain ⟨t,hit⟩ := value
      simp [hit,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

private theorem valueRoom {x : SExpr} (scan : Scanned l cx n (.value x)) : 0 < n := by
  cases l with
  | zero => contradiction
  | succ j =>
    unfold Scanned at scan
    have room := (BodyLimits.Failure.valueSite scan).2
    omega

/-- The scan stays in the parent's context. An entry guard changes
the translation context and environment, but leaves the recordings
alone. The remaining child induction only sees non-leaves or an
actual coercion at the leaf. -/
def ArgumentInput (l k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (scanCx c : Cx)
    (τ : Ty) (x : SExpr) (z : St) (pending : Prop := True) : Prop :=
  (pending → Check.untypedLiteral x = true → BodyStmt.TypeWrite.Survives scanCx z x.sp) ∧
  (¬ BodyExpr.BVLiteral τ x → (Atomic x → c.wantAtRec c.unit x.sp ≠ none) →
    Scanned l scanCx (k-1) (.value x) → ChildValue (k-1) Φ Γ c τ x)

private theorem LiteralOperand.leaf {k : Nat} {x : SExpr} {c : Cx}
    (op : LiteralOperand d l k cx before x w v after τ)
    (scope : literalSource c = literalSource cx) (child : ¬ BodyExpr.BVLiteral τ x)
    (keep : Check.untypedLiteral x = true → BodyStmt.TypeWrite.Survives cx after x.sp)
    (leaf : Atomic x) (plain : c.wantAtRec c.unit x.sp = none) :
    ∃ t, trAt (n+2) Φ Γ c τ x = .ok t := by
  obtain ⟨j,r,m,_,trace⟩ := BodyExpr.traceExpr op.checked
  have layout := trace.intrinsicLayout.trans op.layout
  have body := trace.body
  cases j with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ j =>
    cases leaf with
    | boolean =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [_root_.Surface.Expr.k] at body
      cases body
      obtain rfl := Option.some.inj (show some Ty.bool = some τ from layout)
      exact ⟨_,BodyExpr.boolAt (BodyExpr.boolValue _ plain)⟩
    | integer =>
      rcases BodyExpr.intRun body with int | ⟨_,_,bits,_⟩
      · rw [int] at layout
        obtain rfl := Option.some.inj (show some Ty.int = some τ from layout)
        obtain ⟨t,read,ok,_⟩ := BodyStmt.TypeWrite.agreement op.checked op.recording (keep rfl)
        have actual := (BodyExpr.compatibleLayout ok).trans op.layout
        apply PlainEndpoint.term
        refine ⟨rfl,plain,?_⟩
        rw [(literalReads scope _).2.1]
        simp only [bvAt,read,Bind.bind,Option.bind,actual]
      · obtain ⟨_,_,rfl⟩ := BodyExpr.bitsLayout layout bits
        exact False.elim (child .pos)

private theorem LiteralOperand.inCaller {k : Nat} {x : SExpr} {c : Cx}
    (op : LiteralOperand d l k cx before x w v after τ)
    (scope : literalSource c = literalSource cx) (child : ¬ BodyExpr.BVLiteral τ x)
    (input : ArgumentInput l k Φ Γ cx c τ x after) :
    ∃ t, trAt k Φ Γ c τ x = .ok t := by
  have keep := input.1 trivial
  have scan := op.value child keep
  have room := valueRoom scan
  obtain ⟨i,eq⟩ : ∃ i, k = i+2 := ⟨k-2,by omega⟩
  by_cases bare : Atomic x ∧ c.wantAtRec c.unit x.sp = none
  · rw [eq]
    exact op.leaf scope child keep bare.1 bare.2
  · have term := (input.2 child (fun a h => bare ⟨a,h⟩) scan).term
    rwa [show k-1+1 = k by omega] at term

theorem LiteralOperand.argument {k : Nat} {x : SExpr} {c : Cx}
    (op : LiteralOperand d l k cx before x w v after τ)
    (scope : c = cx ∨ c = cx.deeper) (child : ¬ BodyExpr.BVLiteral τ x)
    (input : ArgumentInput l k Φ Γ cx c τ x after) :
    ∃ t, trAt k Φ Γ c τ x = .ok t := by
  exact op.inCaller (by rcases scope with rfl | rfl <;> rfl) child input

theorem LiteralOperand.atSource {k : Nat} {x : SExpr} {c : Cx}
    (op : LiteralOperand d l k cx before x w v after τ)
    (scope : literalSource c = literalSource cx)
    (input : ArgumentInput l k Φ Γ cx c τ x after) :
    ∃ t, trAt k Φ Γ c τ x = .ok t := by
  by_cases lit : BodyExpr.BVLiteral τ x
  · cases k with
    | zero => have := op.scan; contradiction
    | succ _ =>
      have keep := input.1 trivial (by cases lit <;> rfl)
      obtain ⟨_,hit,ok,_⟩ := BodyStmt.TypeWrite.agreement op.checked op.recording keep
      apply lit.argument
      apply scannedFits op.scan lit
      unfold BodyExpr.NumericRead
      simp only [hit,Bind.bind,Option.bind,(BodyExpr.compatibleLayout ok).trans op.layout]
  · exact op.inCaller scope lit input

theorem LiteralOperand.atCaller {k : Nat} {x : SExpr} {c : Cx}
    (op : LiteralOperand d l k cx before x w v after τ)
    (scope : BodyStmt.caller c = BodyStmt.caller cx)
    (input : ArgumentInput l k Φ Γ cx c τ x after) :
    ∃ t, trAt k Φ Γ c τ x = .ok t :=
  op.atSource (literalSourceOfCaller scope) input

theorem pairsSafe (d : Nat) (pairs : List (SExpr × SExpr)) (a : PairHistory) :
    BodyHistory.Pass.Safe (pairLoop d pairs a) := by
  intro b r
  unfold pairLoop
  apply BodyHistory.Pass.loop
  intro p h
  apply BodyHistory.Pass.seq ((BodyHistory.Pass.step d).exprAt _ _ b r)
  intro k
  apply BodyHistory.Pass.seq ((BodyHistory.Pass.step d).exprAt _ _ b r)
  intro v
  exact BodyHistory.Pass.ret

def EntryInput {kt vt : Ty} (l k : Nat) (c : Cx) (acc : Tm Φ Γ (.map kt vt))
    (key : Tm Φ Γ kt) (x : SExpr) (z : St) (pending : Prop := True) (scanCx : Cx := c) : Prop :=
  if (entryChoice acc key).val then ArgumentInput l k Φ Γ scanCx c vt x z pending
  else ArgumentInput l k Φ (Γ.extend (c.temp "entry") (.pair (.map kt vt) kt)) scanCx c.deeper vt x z pending

private theorem LiteralOperand.entryInCaller {c : Cx} {k : Nat} {kt vt : Ty} {x : SExpr}
    {acc : Tm Φ Γ (.map kt vt)} {key : Tm Φ Γ kt}
    (op : LiteralOperand d l k cx before x w v after vt)
    (scope : literalSource c = literalSource cx)
    (child : EntryInput l k c acc key x after True cx) :
    EntryValue k c acc key x := by
  unfold EntryInput at child
  unfold EntryValue
  split
  · rw [ite_eq_left (by assumption)] at child
    exact op.atSource scope child
  · rw [ite_eq_right (by assumption)] at child
    exact op.atSource scope child

theorem LiteralOperand.entry {k : Nat} {kt vt : Ty} {x : SExpr}
    {acc : Tm Φ Γ (.map kt vt)} {key : Tm Φ Γ kt}
    (op : LiteralOperand d l k cx before x w v after vt)
    (child : EntryInput l k cx acc key x after) :
    EntryValue k cx acc key x := by
  exact op.entryInCaller rfl child

/-- Match each checker prefix to the same translated prefix. The
value induction sees only the branch selected by the actual key.
A committed parent discharges the operand writes when the remaining
history condition is false. -/
def MapChildren (st : St) (d l n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (before after : St) (pairs : List (SExpr × SExpr)) (w : Option Check.Ty) (raw : V)
    (pending : Prop := True) (scanCx : Cx := cx) : Prop :=
  ∀ a b σ ξ r, raw.ty = .map a b →
    Front.lay st Front.layDepth a = some σ → Front.lay st Front.layDepth b = some ξ →
    (pairLoop d pairs (firstPair w)).run before = .ok (r,after) →
    ∀ i x y pre rest h s k m v u, pairs = pre ++ (x,y)::rest → pre.length = i →
      (pairLoop d pre (firstPair w)).run before = .ok (h,s) →
      LiteralOperand d l (n-1-i) scanCx s x h.1 k m σ →
      LiteralOperand d l (n-1-i) scanCx m y h.2.1 v u ξ →
      (pairLoop d rest (advancePair h k v)).run u = .ok (r,after) →
      ArgumentInput l (n-1-i) Φ Γ scanCx cx σ x m pending ∧
      ∀ acc key, trEntries n Φ Γ cx σ ξ pre (Tm.mapEmpty σ ξ) = .ok acc →
        trAt (n-1-i) Φ Γ cx σ x = .ok key →
        EntryInput l (n-1-i) cx acc key y u pending scanCx

theorem mapAtTrace {c : Cx}
    (scope : literalSource c = literalSource cx)
    (visit : BodyExpr.Trace (d+1) before (.mk (.map pairs) sp) w raw after v z)
    (active : before.record = true) (finalState : cx.st = st)
    (target : Front.lay st Front.layDepth v.ty = some τ)
    (plain : cx.wantAtRec cx.unit sp = none) (read : c.tyAt sp = .ok τ)
    (scan : Scanned (l+1) cx (n+1) (.value (.mk (.map pairs) sp)))
    (children : MapChildren st d l n Φ Γ c before after pairs w raw True cx) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.map pairs) sp) τ := by
  have clear := (literalReads scope sp).2.2.trans plain
  obtain ⟨a,b,r,kind,loop⟩ := mapPairsRun visit.body
  obtain ⟨keys,vals⟩ := mapResultLayout visit.body loop kind st Front.layDepth
  have layout := visit.intrinsicLayout.trans target
  rw [kind] at layout
  obtain ⟨σ,ξ,rfl,kl,vl⟩ := mapLayout layout
  obtain ⟨enough,each⟩ := mapVisits plain scan
  apply mapLiteral clear read enough
  intro pre x y rest acc eq translated
  have hit : pairs[pre.length]? = some (x,y) := by simp [eq]
  obtain ⟨key,value⟩ := each pre.length x y hit
  specialize children a b σ ξ r kind kl vl loop
  rw [eq] at loop
  obtain ⟨h,s,k,m,v,u,prior,left,right,last⟩ := pairVisit pre rest loop
  obtain ⟨kt,vt⟩ := pairLayouts left right last st Front.layDepth
  have recKey := ((pairsSafe _ _ _).run (b := true) prior).record.trans active
  have recVal := (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) left).record.trans recKey
  have ko : LiteralOperand d l (n-1-pre.length) cx s x h.1 k m σ :=
    ⟨left,recKey,by rw [finalState]; exact kt.trans (keys.trans kl),key⟩
  have vo : LiteralOperand d l (n-1-pre.length) cx m y h.2.1 v u ξ :=
    ⟨right,recVal,by rw [finalState]; exact vt.trans (vals.trans vl),value⟩
  obtain ⟨lhs,rhs⟩ := children pre.length x y pre rest h s k m v u eq rfl prior ko vo last
  obtain ⟨a,found⟩ := ko.atSource scope lhs
  exact ⟨a,found,vo.entryInCaller scope (rhs acc a translated found)⟩

theorem scannedMapLiteral
    (here : BodyExpr.ExprReached rs (d+1) before (.mk (.map pairs) sp) w raw after v z
      (n+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (keep : BodyStmt.TypeWrite.Survives cx z sp)
    (scan : Scanned (l+1) cx (n+1) (.value (.mk (.map pairs) sp)))
    (children : MapChildren st d l n Φ Γ cx before after pairs w raw) :
    BodyExpr.Ready (n+1) Φ Γ cx (.mk (.map pairs) sp) τ := by
  exact mapAtTrace rfl here.toTrace here.recording here.finalState here.layout plain
    (reachedLayout here keep) scan children

/-- The operand's scanner budget belongs to the original caller.
Each nested entry starts from the actual translated prefix in the
current environment and uses the key to select its value branch. -/
theorem LiteralOperand.mapChild {c : Cx}
    (op : LiteralOperand (d+3) (l+1) (n+2) cx before (.mk (.map pairs) sp) w v z τ)
    (scope : literalSource c = literalSource cx)
    (plain : cx.wantAtRec cx.unit sp = none)
    (keep : BodyStmt.TypeWrite.Survives cx z sp)
    (children : ∀ raw after, BodyExpr.Trace (d+1) before (.mk (.map pairs) sp) w raw after v z →
      MapChildren cx.st d l n Φ Γ c before after pairs w raw True cx) :
    ChildValue (n+1) Φ Γ c τ (.mk (.map pairs) sp) := by
  obtain ⟨i,r,m,depth,visit⟩ := BodyExpr.traceExpr op.checked
  have same : i = d+1 := by omega
  subst i
  have scan := op.value (by intro direct; cases direct) (fun _ => keep)
  exact ChildValue.ofReady (mapAtTrace scope visit op.recording rfl op.layout plain
    (op.read scope keep) scan (children r m visit))

theorem nonemptySetRun (items : xs ≠ [])
    (run : (Check.exprBodyAt (d+1) (.mk (.set xs) sp) w).run before = .ok (raw,after)) :
    ∃ vs t, (Check.sameTypeAt d xs (elementWant w)).run before = .ok ((vs,t),after) ∧
      raw.ty = .set t := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [Check.exprBodyAt.eq_def] at run
    simp only [_root_.Surface.Expr.k,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨⟨vs,t⟩,s,items,last⟩ := bindRun run
    cases last
    exact ⟨vs,t,items,rfl⟩

abbrev SetHistory := Option Check.Ty × List V
abbrev Pivot := Option (Nat × V)

def findPivot (xs : List SExpr) : Check.M (Option Nat) :=
  (List.range xs.length).findM? fun i => do return !(← Check.needsContext xs[i]!)

theorem pivotInBounds {i : Nat} {b s : St}
    (run : (findPivot xs).run b = .ok (some i,s)) : i < xs.length := by
  suffices ∀ is_ : List Nat, ∀ a : St,
      (is_.findM? fun j => do return !(← Check.needsContext xs[j]!)).run a = .ok (some i,s) →
      i ∈ is_ from List.mem_range.mp (this _ _ run)
  intro indices
  induction indices with
  | nil => intro a check; rw [List.findM?] at check; cases check
  | cons j js ih =>
    intro a check
    rw [List.findM?] at check
    obtain ⟨r,u,_,rest⟩ := BodyHistory.bindRun check
    cases r with
    | false => exact List.mem_cons_of_mem _ (ih u rest)
    | true =>
      cases rest
      simp

/-- Looking for a context-free element may descend through several
nested sets before it reaches a leaf. Even a successful short circuit
leaves the entire checker state unchanged. -/
theorem LiteralTree.probe {plain : Span → Prop} {x : SExpr} {flag : Bool}
    (tree : LiteralTree plain x)
    (run : (Check.needsContextAt d x).run before = .ok (flag,after)) :
    after = before := by
  induction d generalizing x before after flag with
  | zero => rw [Check.needsContextAt] at run; contradiction
  | succ d ih =>
    cases tree with
    | atom leaf _ => cases leaf <;> cases run <;> rfl
    | map => cases run; rfl
    | @set xs pos _ items =>
      rw [Check.needsContextAt.eq_def] at run
      simp only [_root_.Surface.Expr.k] at run
      induction xs generalizing before flag with
      | nil => cases run; rfl
      | cons x xs tail =>
        rw [List.allM_cons] at run
        obtain ⟨test,a,first,rest⟩ := bindRun run
        cases ih (items x (by simp)) first
        cases test with
        | false => cases rest; rfl
        | true => exact tail (fun y mem => items y (List.mem_cons_of_mem _ mem)) rest

/-- Inference may skip empty sets or exhaust the entire list.
Neither successful search path changes the input of the next check. -/
theorem LiteralTree.pivotState {plain : Span → Prop} {found : Option Nat}
    (items : ∀ x ∈ xs, LiteralTree plain x)
    (run : (findPivot xs).run before = .ok (found,after)) :
    after = before := by
  suffices ∀ is_ : List Nat, (∀ i ∈ is_, i < xs.length) →
      (is_.findM? fun j => do return !(← Check.needsContext xs[j]!)).run before =
        .ok (found,after) → after = before from
    this _ (fun _ h => List.mem_range.mp h) run
  intro indices
  induction indices with
  | nil => intro _ search; rw [List.findM?] at search; cases search; rfl
  | cons i rest ih =>
    intro valid search
    rw [List.findM?] at search
    obtain ⟨test,s,hit,tail⟩ := bindRun search
    obtain ⟨flag,u,read,done⟩ := bindRun hit
    have mem : xs[i]! ∈ xs := by
      rw [getElem!_pos xs i (valid i (by simp))]
      exact List.getElem_mem _
    cases (items _ mem).probe (d := checkDepth) read
    cases done
    split at tail
    · cases tail; rfl
    · exact ih (fun j h => valid j (List.mem_cons_of_mem _ h)) tail

/-- A context-free element may be checked before the ordinary loop.
The index, state and result all come from this run. -/
inductive SetStart (d : Nat) (xs : List SExpr) (before : St) :
    Option Check.Ty → Pivot → St → Prop where
  | expected (t : Check.Ty) : SetStart d xs before (some t) none before
  | absent {s} (find : (findPivot xs).run before = .ok (none,s)) :
      SetStart d xs before none none s
  | found {i a v b} (find : (findPivot xs).run before = .ok (some i,a))
      (check : (Check.exprAt d xs[i]! none).run a = .ok (v,b)) :
      SetStart d xs before none (some (i,v)) b

def setSeed (w : Option Check.Ty) (p : Pivot) : SetHistory :=
  (match p with | none => w | some (_,v) => some (Check.siblingTy v.ty),[])

def advanceSet (a : SetHistory) (v : V) : SetHistory :=
  (a.1.orElse fun _ => some v.ty,a.2 ++ [v])

def readElement (d : Nat) (xs : List SExpr) (p : Pivot) (i : Nat) (w : Option Check.Ty) : Check.M V :=
  match p with
  | some (j,v) => if j == i then pure v else Check.exprAt d xs[i]! w
  | none => Check.exprAt d xs[i]! w

private def setStep (d : Nat) (xs : List SExpr) (p : Pivot) (i : Nat)
    (h : SetHistory) : Check.M (ForInStep SetHistory) := do
  let v ← match p with
    | some (j,v) => if j == i then pure v else Check.exprAt d xs[i]! h.1
    | none => Check.exprAt d xs[i]! h.1
  return .yield (advanceSet h v)

private theorem stepRead (i : Nat) (h : SetHistory) (p : Pivot) :
    setStep d xs p i h = (do
      let v ← readElement d xs p i h.1
      return .yield (advanceSet h v)) := by
  rcases p with _ | ⟨j,v⟩
  · rfl
  · by_cases eq : j = i <;> simp [setStep,readElement,eq]

def setLoop (d : Nat) (xs : List SExpr) (p : Pivot) (is_ : List Nat)
    (a : SetHistory) : Check.M SetHistory :=
  forIn is_ a (setStep d xs p)

def finishSet (p : Pivot) (a : SetHistory) : List V × Check.Ty :=
  match p with
  | some (_,v) =>
    let t := Check.joinSiblings v.ty (a.2.map (·.ty))
    (a.2.map (Check.coerce · t), t)
  | none => (a.2,a.1.get!)

theorem setLoopRun {vs : List V} {t : Check.Ty}
    (run : (Check.sameTypeAt (d+1) xs w).run before = .ok ((vs,t),after)) :
    ∃ p s r, SetStart d xs before w p s ∧
      (setLoop d xs p (List.range xs.length) (setSeed w p)).run s = .ok (r,after) ∧
      finishSet p r = (vs,t) := by
  rw [Check.sameTypeAt.eq_def] at run
  cases w with
  | some t =>
    obtain ⟨h,m,loop,last⟩ := bindRun run
    cases last
    exact ⟨none,before,h,.expected t,loop,rfl⟩
  | none =>
    obtain ⟨o,s,find,body⟩ := bindRun run
    cases o with
    | none =>
      obtain ⟨h,m,loop,last⟩ := bindRun body
      cases last
      exact ⟨none,s,h,.absent find,loop,rfl⟩
    | some i =>
      obtain ⟨v,u,check,tail⟩ := bindRun body
      obtain ⟨h,m,loop,last⟩ := bindRun tail
      cases last
      exact ⟨some (i,v),u,h,.found find check,loop,rfl⟩

theorem setCons {i : Nat} {is_ : List Nat} {a r : SetHistory} {p : Pivot} :
    (setLoop d xs p (i::is_) a).run before = .ok (r,after) ↔
    ∃ v u, (readElement d xs p i a.1).run before = .ok (v,u) ∧
      (setLoop d xs p is_ (advanceSet a v)).run u = .ok (r,after) := by
  simp only [setLoop,List.forIn_cons,stepRead,bind_assoc,pure_bind]
  constructor
  · intro run
    obtain ⟨v,u,read,done⟩ := bindRun run
    exact ⟨v,u,read,done⟩
  · rintro ⟨v,u,read,done⟩
    simp only [StateT.run_bind,read,BodyHistory.okBind]
    exact done

private theorem splitSetLoop {i : Nat} {a r : SetHistory} {p : Pivot}
    (pre rest : List Nat)
    (run : (setLoop d xs p (pre ++ i::rest) a).run before = .ok (r,after)) :
    ∃ h b v u, (setLoop d xs p pre a).run before = .ok (h,b) ∧
      (readElement d xs p i h.1).run b = .ok (v,u) ∧
      (setLoop d xs p rest (advanceSet h v)).run u = .ok (r,after) := by
  induction pre generalizing a before with
  | nil =>
    obtain ⟨v,u,read,done⟩ := setCons.mp run
    exact ⟨a,before,v,u,rfl,read,done⟩
  | cons j pre ih =>
    obtain ⟨a',u,read,tail⟩ := setCons.mp run
    obtain ⟨h,s,v,b,prior,checked⟩ := ih tail
    exact ⟨h,s,v,b,setCons.mpr ⟨a',u,read,prior⟩,checked⟩

/-- Identify the checker call behind an element, which can be the
preliminary check or an iteration after that check. -/
inductive ElementCheck (d : Nat) (xs : List SExpr) (before start : St) (p : Pivot) (i : Nat) (x : SExpr)
    (b : St) (target : Option Check.Ty) (v : V) (u : St)
    (visit : St → Option Check.Ty → St → Prop :=
      fun a w z => (Check.exprAt d x w).run a = .ok (v,z)) : Prop where
  | reused {a} (pivot : p = some (i,v)) (skip : u = b)
      (find : (findPivot xs).run before = .ok (some i,a))
      (check : visit a none start) :
      ElementCheck d xs before start p i x b target v u visit
  | fresh (other : ∀ j a, p = some (j,a) → j ≠ i)
      (check : visit b target u) :
      ElementCheck d xs before start p i x b target v u visit

theorem elementVisit {i : Nat} {x : SExpr} {p : Pivot} {s : St} {r : SetHistory}
    (hit : xs[i]? = some x)
    (init : SetStart d xs before w p s)
    (loop : (setLoop d xs p (List.range xs.length) (setSeed w p)).run s = .ok (r,after)) :
    ∃ pre rest h b v u, List.range xs.length = pre ++ i::rest ∧ pre.length = i ∧
      (setLoop d xs p pre (setSeed w p)).run s = .ok (h,b) ∧
      ElementCheck d xs before s p i x b h.1 v u ∧
      (setLoop d xs p rest (advanceSet h v)).run u = .ok (r,after) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  obtain ⟨pre,rest,eq,len⟩ := splitIndex (List.getElem?_range lt)
  rw [eq] at loop
  obtain ⟨h,b,v,u,prior,read,last⟩ := splitSetLoop pre rest loop
  refine ⟨pre,rest,h,b,v,u,eq,len,prior,?_,last⟩
  have item := List.getElem!_of_getElem? hit
  rcases p with _ | ⟨j,a⟩
  · exact .fresh (by simp) (by simpa only [readElement,item] using read)
  · by_cases same : j = i
    · subst j
      cases init with
      | found find check =>
        simp only [readElement,beq_self_eq_true,↓reduceIte] at read
        cases read
        exact .reused rfl rfl find (by rw [← item]; exact check)
    · exact .fresh (by rintro j a eq; cases eq; exact same) (by simpa [readElement,item,same] using read)

private theorem setTarget {p : Pivot} {h r : SetHistory} {t : Check.Ty} {indices}
    (loop : (setLoop d xs p indices h).run before = .ok (r,after))
    (known : h.1 = some t) : r.1 = some t := by
  induction indices generalizing before h with
  | nil => cases loop; exact known
  | cons i is_ ih =>
    obtain ⟨a,b,_,tail⟩ := setCons.mp loop
    apply ih tail
    simp [advanceSet,known]

/-- Match an element's own result to the final layout. A pivot is
reused without another check, while all fresh elements after it use
the widened expectation. Without a pivot the first check fixes the
expectation for the rest of the loop. -/
theorem ElementCheck.layout {x : SExpr} {s b u : St} {i : Nat} {p : Pivot}
    {h r : SetHistory} {pre rest} {vs : List V} {t : Check.Ty}
    (check : ElementCheck d xs before s p i x b h.1 v u)
    (prior : (setLoop d xs p pre (setSeed w p)).run s = .ok (h,b))
    (last : (setLoop d xs p rest (advanceSet h v)).run u = .ok (r,after))
    (done : finishSet p r = (vs,t)) (st : St) (n : Nat) :
    Front.lay st n v.ty = Front.lay st n t := by
  cases check with
  | reused pivot =>
    subst p
    cases done
    exact (joinLayout ..).symm
  | fresh _ run =>
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
    rcases p with _ | ⟨j,a⟩
    · cases done
      change Front.lay st n v.ty = Front.lay st n r.1.get!
      cases known : h.1 with
      | none =>
        have endTy := setTarget (t := v.ty) last (by simp [advanceSet,known])
        rw [endTy]; rfl
      | some ty =>
        have endTy := setTarget (t := ty) last (by simp [advanceSet,known])
        rw [known] at trace
        rw [endTy]
        exact trace.expectedLayout
    · cases done
      have target := setTarget (t := Check.siblingTy a.ty) prior rfl
      rw [target] at trace
      exact trace.expectedLayout.trans (((siblingLayouts st n).1 _).trans (joinLayout ..).symm)

theorem pivotSafe (xs : List SExpr) : BodyHistory.Pass.Safe (findPivot xs) := by
  intro b r
  unfold findPivot
  apply BodyHistory.Pass.findM
  intro i
  apply BodyHistory.Pass.seq (BodyHistory.Pass.Safe.needsContext _ b r)
  intro _
  exact BodyHistory.Pass.ret

private theorem startRecord {p : Pivot} {s : St} (init : SetStart d xs before w p s)
    (active : before.record = true) : s.record = true := by
  cases init with
  | expected => exact active
  | absent find => exact ((pivotSafe _).run (b := true) find).record.trans active
  | found find check =>
    have first := ((pivotSafe _).run (b := true) find).record.trans active
    exact (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) check).record.trans first

theorem elementsSafe (d : Nat) (xs : List SExpr) (p : Pivot) (indices : List Nat)
    (a : SetHistory) : BodyHistory.Pass.Safe (setLoop d xs p indices a) := by
  intro b r
  unfold setLoop
  apply BodyHistory.Pass.loop
  intro i h
  rw [stepRead]
  apply BodyHistory.Pass.seq
  · unfold readElement
    split
    · split
      · exact BodyHistory.Pass.ret
      · exact (BodyHistory.Pass.step d).exprAt _ _ b r
    · exact (BodyHistory.Pass.step d).exprAt _ _ b r
  · intro _
    exact BodyHistory.Pass.ret

/-- A reused element was recorded before the loop. A fresh one was
recorded after its precise prefix. The suffix begins at the loop
state in both cases. -/
theorem ElementCheck.operand {x : SExpr} {s b u : St} {i k : Nat} {p : Pivot}
    {h : SetHistory} {pre}
    (check : ElementCheck d xs before s p i x b h.1 v u)
    (active : before.record = true) (init : SetStart d xs before w p s)
    (prior : (setLoop d xs p pre (setSeed w p)).run s = .ok (h,b))
    (layout : Front.lay cx.st Front.layDepth v.ty = some τ)
    (scan : AtTypeScan l cx k x) :
    ElementCheck d xs before s p i x b h.1 v u
      (fun a t z => LiteralOperand d l k cx a x t v z τ) := by
  cases check with
  | reused pivot skip find run =>
    have first := ((pivotSafe _).run (b := true) find).record.trans active
    exact .reused pivot skip find ⟨run,first,layout,scan⟩
  | fresh other run =>
    have next := ((elementsSafe _ _ _ _ _).run (b := true) prior).record.trans (startRecord init active)
    exact .fresh other ⟨run,next,layout,scan⟩

/-- The prechecked pivot wrote at the start of the loop. Reusing it
does not write at the loop's current index. -/
def elementPost (p : Pivot) (i : Nat) (start u : St) : St :=
  if p.map Prod.fst = some i then start else u

theorem ElementCheck.atPost {x : SExpr} {s b u : St} {i k : Nat} {p : Pivot}
    (check : ElementCheck d xs before s p i x b w v u
      (fun a t z => LiteralOperand d l k cx a x t v z τ)) :
    ∃ a t, LiteralOperand d l k cx a x t v (elementPost p i s u) τ := by
  cases check with
  | reused pivot _ _ op =>
    simp only [elementPost,pivot,Option.map_some,↓reduceIte]
    exact ⟨_,_,op⟩
  | fresh other op =>
    have ne : p.map Prod.fst ≠ some i := by
      rintro eq
      obtain ⟨⟨j,y⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact other j y hit rfl
    rw [elementPost,ite_eq_right ne]
    exact ⟨_,_,op⟩

def SetChildren (st : St) (d l n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (before after : St) (xs : List SExpr) (w : Option Check.Ty) (raw : V)
    (pending : Prop := True) (scanCx : Cx := cx) : Prop :=
  ∀ vs t σ p s r, raw.ty = .set t → Front.lay st Front.layDepth t = some σ →
    (Check.sameTypeAt (d+1) xs (elementWant w)).run before = .ok ((vs,t),after) →
    SetStart d xs before (elementWant w) p s →
    (setLoop d xs p (List.range xs.length) (setSeed (elementWant w) p)).run s = .ok (r,after) →
    finishSet p r = (vs,t) →
    ∀ i x pre rest h b v u, xs[i]? = some x → List.range xs.length = pre ++ i::rest →
      pre.length = i → (setLoop d xs p pre (setSeed (elementWant w) p)).run s = .ok (h,b) →
      ElementCheck d xs before s p i x b h.1 v u
        (fun a t z => LiteralOperand d l (n-1-i) scanCx a x t v z σ) →
      (setLoop d xs p rest (advanceSet h v)).run u = .ok (r,after) →
      ArgumentInput l (n-1-i) Φ Γ scanCx cx σ x (elementPost p i s u) pending

private theorem elementsInCaller {c : Cx} {t : Check.Ty} {vs : List V}
    (scope : literalSource c = literalSource cx)
    (active : before.record = true) (finalState : cx.st = st)
    (run : (Check.sameTypeAt (d+1) xs (elementWant w)).run before = .ok ((vs,t),after))
    (kind : raw.ty = .set t) (layout : Front.lay st Front.layDepth t = some τ)
    (each : ∀ i x, xs[i]? = some x → AtTypeScan l cx (n-1-i) x)
    (children : SetChildren st d l n Φ Γ c before after xs w raw True cx) :
    Elements n Φ Γ c τ xs := by
  obtain ⟨p,s,r,init,loop,done⟩ := setLoopRun run
  intro i x hit
  obtain ⟨pre,rest,h,b,v,u,eq,len,prior,check,last⟩ := elementVisit hit init loop
  have scan := each i x hit
  have childLayout := (check.layout prior last done st Front.layDepth).trans layout
  have op := check.operand active init prior (by rw [finalState]; exact childLayout) scan
  obtain ⟨_,_,operand⟩ := op.atPost
  apply operand.atSource scope
  exact children vs t τ p s r kind layout run init loop done
    i x pre rest h b v u hit eq len prior op last

/-- A set used by membership can bypass translation of the outer set.
It still uses the same checked prefix, element and suffix as a value
literal. Direct fixed-width literals need no recursive hypothesis. -/
theorem setElementTerms {t : Check.Ty} {vs : List V}
    (active : before.record = true) (finalState : cx.st = st)
    (run : (Check.sameTypeAt (d+1) xs (elementWant w)).run before = .ok ((vs,t),after))
    (kind : raw.ty = .set t) (layout : Front.lay st Front.layDepth t = some τ)
    (each : ∀ i x, xs[i]? = some x → AtTypeScan l cx (n-1-i) x)
    (children : SetChildren st d l n Φ Γ cx before after xs w raw) :
    Elements n Φ Γ cx τ xs := by
  exact elementsInCaller rfl active finalState run kind layout each children

theorem setAtTrace {c : Cx}
    (scope : literalSource c = literalSource cx)
    (visit : BodyExpr.Trace (d+1) before (.mk (.set xs) sp) w raw after v z)
    (active : before.record = true) (finalState : cx.st = st)
    (target : Front.lay st Front.layDepth v.ty = some τ)
    (plain : cx.wantAtRec cx.unit sp = none) (read : c.tyAt sp = .ok τ)
    (scan : Scanned (l+1) cx (n+1) (.value (.mk (.set xs) sp)))
    (children : ∀ j, d = j+1 → xs ≠ [] → SetChildren st j l n Φ Γ c before after xs w raw True cx) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.set xs) sp) τ := by
  have clear := (literalReads scope sp).2.2.trans plain
  obtain ⟨enough,each,empty⟩ := setVisits plain scan
  by_cases nil : xs = []
  · subst xs
    have same := (literalReads scope sp).1
    rcases empty rfl with ⟨σ,hit⟩ | ⟨k,v,hit⟩
    · rw [← same,read] at hit
      cases hit
      exact setLiteral clear read enough (by simp [Elements])
    · rw [← same,read] at hit
      cases hit
      exact emptyBracesMap clear read
  obtain ⟨vs,t,run,kind⟩ := nonemptySetRun nil visit.body
  have layout := visit.intrinsicLayout.trans target
  rw [kind] at layout
  obtain ⟨σ,rfl,lay⟩ := setLayout layout
  cases d with
  | zero => rw [Check.sameTypeAt] at run; contradiction
  | succ j =>
    exact setLiteral clear read enough
      (elementsInCaller scope active finalState run kind lay each (children j rfl nil))

/-- Empty braces use the recorded layout directly. Only a nonempty
literal enters sameTypeAt and can reuse a preliminary element check. -/
theorem scannedSetLiteral
    (here : BodyExpr.ExprReached rs (d+1) before (.mk (.set xs) sp) w raw after v z
      (n+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (keep : BodyStmt.TypeWrite.Survives cx z sp)
    (scan : Scanned (l+1) cx (n+1) (.value (.mk (.set xs) sp)))
    (children : ∀ j, d = j+1 → xs ≠ [] → SetChildren st j l n Φ Γ cx before after xs w raw) :
    BodyExpr.Ready (n+1) Φ Γ cx (.mk (.set xs) sp) τ := by
  exact setAtTrace rfl here.toTrace here.recording here.finalState here.layout plain
    (reachedLayout here keep) scan children

/-- A set inside another literal uses its operand trace and indexed
allowance. In a guarded entry the scan stays in the original caller,
while each element translates under the actual entry temporary. -/
theorem LiteralOperand.setChild {c : Cx}
    (op : LiteralOperand (d+3) (l+1) (n+2) cx before (.mk (.set xs) sp) w v z τ)
    (scope : literalSource c = literalSource cx)
    (plain : cx.wantAtRec cx.unit sp = none)
    (keep : BodyStmt.TypeWrite.Survives cx z sp)
    (children : ∀ raw after, BodyExpr.Trace (d+1) before (.mk (.set xs) sp) w raw after v z →
      ∀ j, d = j+1 → xs ≠ [] → SetChildren cx.st j l n Φ Γ c before after xs w raw True cx) :
    ChildValue (n+1) Φ Γ c τ (.mk (.set xs) sp) := by
  obtain ⟨i,r,m,depth,visit⟩ := BodyExpr.traceExpr op.checked
  have same : i = d+1 := by omega
  subst i
  have scan := op.value (by intro direct; cases direct) (fun _ => keep)
  exact ChildValue.ofReady (setAtTrace scope visit op.recording rfl op.layout plain
    (op.read scope keep) scan (children r m visit))

private theorem sameDestination (t : Check.Ty) : Check.needsCoerce t t = false := by
  rw [Check.needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]

/-- A map expectation fixes both loop targets before the first pair.
Any conversions of computed children happen inside the body. -/
theorem mapNoCoerce
    (body : (Check.exprBodyAt (d+1) (.mk (.map pairs) sp) w).run before = .ok (raw,after)) :
    ∀ t, w = some t → Check.needsCoerce raw.ty t = false := by
  intro target eq
  subst w
  obtain ⟨_,_,r,shape,loop⟩ := mapPairsRun body
  rw [shape]
  cases target <;> try rfl
  rename_i k t
  obtain ⟨keys,values,_⟩ := pairTargets (kt := k) (vt := t) loop rfl rfl
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  obtain ⟨res,s,actual,last⟩ := bindRun body
  change (pairLoop d pairs (firstPair (some (.map k t)))).run before = .ok (res,s) at actual
  rw [loop] at actual
  cases actual
  rcases head : r.2.2.head? with _ | ⟨_,_⟩ <;>
    simp only [keys,values,head] at last <;> cases last <;> cases shape <;> exact sameDestination _

theorem mapNoDestination
    (body : (Check.exprBodyAt (d+1) (.mk (.map pairs) sp) w).run before = .ok (raw,after)) :
    NoDestination raw w := by
  exact fun t eq => .inl (mapNoCoerce body t eq)

/-- An expected set element type is already the loop target. Empty
braces take the expectation directly, including a map expectation. -/
theorem setNoCoerce
    (body : (Check.exprBodyAt (d+1) (.mk (.set xs) sp) w).run before = .ok (raw,after)) :
    ∀ t, w = some t → Check.needsCoerce raw.ty t = false := by
  intro target eq
  subst w
  by_cases empty : xs = []
  · subst xs
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k,List.isEmpty_nil,↓reduceIte] at body
    cases target <;> cases body <;> exact sameDestination _
  obtain ⟨_,_,run,shape⟩ := nonemptySetRun empty body
  rw [shape]
  cases target <;> try rfl
  rename_i t
  cases d with
  | zero => rw [Check.sameTypeAt] at run; contradiction
  | succ d =>
    obtain ⟨p,s,r,init,loop,done⟩ := setLoopRun run
    cases init
    have known := setTarget (t := t) loop rfl
    cases done
    change Check.needsCoerce (.set r.1.get!) (.set t) = false
    rw [known]
    exact sameDestination _

theorem setNoDestination
    (body : (Check.exprBodyAt (d+1) (.mk (.set xs) sp) w).run before = .ok (raw,after)) :
    NoDestination raw w := by
  exact fun t eq => .inl (setNoCoerce body t eq)

/-- A check which needs no coercion cannot narrow a literal in place
either. In this case expectedV preserves the intrinsic exit itself,
including any coercions recorded inside the expression body. -/
theorem unchangedExit {x : SExpr}
    (visit : BodyExpr.Trace d before x w raw after v z)
    (plain : ∀ t, w = some t → Check.needsCoerce raw.ty t = false) :
    (Check.exprInnerAt (d+1) x w).run before = .ok (raw,z) := by
  obtain ⟨m,inner,meet,_⟩ := visit.continuation
  suffices z = m by rwa [this]
  cases w with
  | none => cases meet; rfl
  | some t =>
    have ok := visit.accepts t rfl
    have no := plain t rfl
    have narrow : Check.narrowsToNat raw.ty t = false := by
      rw [Check.needsCoerce.eq_def] at no
      split at no
      · rename_i eq
        rw [← beq_iff_eq.mp eq]
        cases raw.ty <;> rfl
      split at no
      · contradiction
      exact Bool.eq_false_iff.mpr (by assumption)
    simp only [Check.expectedV,Check.expectTy,ok,narrow,no,Bool.not_true,Bool.false_and,
      Bool.false_eq_true,↓reduceIte,pure_bind] at meet
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at meet
      | split at meet
      | cases meet
    all_goals rfl

private theorem loopTables {p : Pivot} {indices : List Nat} {a r : SetHistory}
    (each : ∀ i ∈ indices, PreservesWants xs[i]!)
    (loop : (setLoop d xs p indices a).run before = .ok (r,after)) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  induction indices generalizing a before with
  | nil => cases loop; exact ⟨rfl,rfl⟩
  | cons i rest ih =>
    obtain ⟨v,u,read,last⟩ := setCons.mp loop
    obtain ⟨ordinary,instanceEq⟩ := ih (fun j mem => each j (List.mem_cons_of_mem _ mem)) last
    rw [ordinary,instanceEq]
    unfold readElement at read
    split at read
    · split at read
      · cases read; exact ⟨rfl,rfl⟩
      · exact each i (by simp) read
    · exact each i (by simp) read

private theorem setTablesOf {plain : Span → Prop} {vs : List V} {t : Check.Ty}
    (items : ∀ x ∈ xs, LiteralTree plain x)
    (each : ∀ x ∈ xs, PreservesWants x)
    (run : (Check.sameTypeAt (d+1) xs w).run before = .ok ((vs,t),after)) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  obtain ⟨p,s,r,init,loop,_⟩ := setLoopRun run
  have perIndex (i : Nat) (lt : i < xs.length) : PreservesWants xs[i]! := by
    rw [getElem!_pos xs i lt]
    exact each _ (List.getElem_mem _)
  obtain ⟨ordinary,instanceEq⟩ := loopTables (fun i h => perIndex i (List.mem_range.mp h)) loop
  rw [ordinary,instanceEq]
  cases init with
  | expected => exact ⟨rfl,rfl⟩
  | absent find =>
    cases LiteralTree.pivotState items find
    exact ⟨rfl,rfl⟩
  | found find check =>
    cases LiteralTree.pivotState items find
    exact perIndex _ (pivotInBounds find) check

/-- In an inferred nonempty scalar set the first element supplies
the pivot. The loop reuses it without changing either table. -/
theorem setTables {vs : List V} {t : Check.Ty}
    (atoms : ∀ x ∈ xs, Atomic x)
    (run : (Check.sameTypeAt (d+1) xs w).run before = .ok ((vs,t),after)) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  exact setTablesOf (plain := fun _ => True) (fun x mem => .atom (atoms x mem) trivial)
    (fun x mem => atomicTables (atoms x mem)) run

private theorem mapVisitTables
    (visit : BodyExpr.Trace (d+1) before (.mk (.map pairs) sp) w raw after v z)
    (keys : ∀ p ∈ pairs, PreservesWants p.1)
    (values : ∀ p ∈ pairs, PreservesWants p.2) :
    z.wantAt = before.wantAt ∧ z.monoWant = before.monoWant := by
  obtain ⟨_,_,_,_,loop⟩ := mapPairsRun visit.body
  obtain ⟨base,mono⟩ := pairTablesOf keys values loop
  obtain ⟨ordinary,instanceEq⟩ := destinationTables visit (mapNoDestination visit.body)
  exact ⟨ordinary.trans base,instanceEq.trans mono⟩

private theorem setBodyTables {plain : Span → Prop}
    (body : (Check.exprBodyAt (d+1) (.mk (.set xs) sp) w).run before = .ok (raw,after))
    (items : ∀ x ∈ xs, LiteralTree plain x)
    (each : ∀ x ∈ xs, PreservesWants x) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  by_cases empty : xs = []
  · subst xs
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k,List.isEmpty_nil,↓reduceIte] at body
    split at body
    · cases body; exact ⟨rfl,rfl⟩
    · cases body; exact ⟨rfl,rfl⟩
    · contradiction
  obtain ⟨_,_,run,_⟩ := nonemptySetRun empty body
  cases d with
  | zero => rw [Check.sameTypeAt] at run; contradiction
  | succ d => exact setTablesOf items each run

private theorem setVisitTables {plain : Span → Prop}
    (visit : BodyExpr.Trace (d+1) before (.mk (.set xs) sp) w raw after v z)
    (items : ∀ x ∈ xs, LiteralTree plain x)
    (each : ∀ x ∈ xs, PreservesWants x) :
    z.wantAt = before.wantAt ∧ z.monoWant = before.monoWant := by
  obtain ⟨ordinary,instanceEq⟩ := destinationTables visit (setNoDestination visit.body)
  rw [ordinary,instanceEq]
  exact setBodyTables visit.body items each

/-- Pointwise preservation for a whole literal includes the
ordinary fallback and every instance key at every unit. -/
theorem atomicMapTables
    (visit : BodyExpr.Trace (d+1) before (.mk (.map pairs) sp) w raw after v z)
    (atoms : ∀ p ∈ pairs, Atomic p.1 ∧ Atomic p.2) :
    z.wantAt = before.wantAt ∧ z.monoWant = before.monoWant := by
  exact mapVisitTables visit (fun p mem => atomicTables (atoms p mem).1)
    (fun p mem => atomicTables (atoms p mem).2)

theorem atomicSetTables
    (visit : BodyExpr.Trace (d+1) before (.mk (.set xs) sp) w raw after v z)
    (atoms : ∀ x ∈ xs, Atomic x) :
    z.wantAt = before.wantAt ∧ z.monoWant = before.monoWant := by
  exact setVisitTables (plain := fun _ => True) visit (fun x mem => .atom (atoms x mem) trivial)
    (fun x mem => atomicTables (atoms x mem))

/-- A whole tree preserves both tables for any initial contents.
No assumption about coercion lookups at the tree's spans is needed. -/
theorem LiteralTree.tables {plain : Span → Prop} {x : SExpr}
    (tree : LiteralTree plain x)
    (run : (Check.exprAt d x w).run before = .ok (v,after)) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  induction tree generalizing d before after w v with
  | atom leaf _ => exact atomicTables leaf run
  | set _ items each =>
    obtain ⟨_,_,_,visit⟩ := literalVisit run
    exact setVisitTables visit items each
  | map _ _ _ keys values =>
    obtain ⟨_,_,_,visit⟩ := literalVisit run
    exact mapVisitTables visit keys values

/-- Preserve the instance lookup and its ordinary fallback at any
unit and span, even when the caller already has a destination. -/
theorem LiteralTree.wantAtRec {plain : Span → Prop} {x : SExpr}
    (tree : LiteralTree plain x)
    (run : (Check.exprAt d x w).run before = .ok (v,after))
    (c : Cx) (unit : Nat) (pos : Span) :
    ({ c with st := after } : Cx).wantAtRec unit pos =
      ({ c with st := before } : Cx).wantAtRec unit pos := by
  obtain ⟨ordinary,mono⟩ := tree.tables run
  simp only [Cx.wantAtRec,ordinary,mono]

/-- Membership in an integer literal set can omit expectedV entirely.
The intrinsic visit still preserves both tables for a literal probe or
a fixed-width suffix. -/
theorem intrinsicProbeTables {plain : Span → Prop} {x : SExpr}
    (syntaxOk : LiteralTree plain x ∨ ∃ text pos, x = .mk (.bitVec text) pos)
    (run : (Check.exprInnerAt d x (some .int)).run before = .ok (v,after)) :
    after.wantAt = before.wantAt ∧ after.monoWant = before.monoWant := by
  cases d with
  | zero => rw [Check.exprInnerAt] at run; contradiction
  | succ d =>
    obtain ⟨mid,body⟩ := BodyExpr.innerRun run
    obtain ⟨one,two⟩ := innerWants body run
    rw [one,two]
    cases d with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ d =>
      rcases syntaxOk with tree | ⟨text,pos,rfl⟩
      · cases tree with
        | atom leaf _ =>
          cases leaf <;> rw [Check.exprBodyAt.eq_def] at body <;>
            simp only [_root_.Surface.Expr.k] at body <;> cases body <;> exact ⟨rfl,rfl⟩
        | set _ items =>
          exact setBodyTables body items (fun x h => (items x h).tables)
        | map _ keys values =>
          obtain ⟨_,_,_,_,loop⟩ := mapPairsRun body
          exact pairTablesOf (fun p h => (keys p h).tables) (fun p h => (values p h).tables) loop
      · rw [Check.exprBodyAt.eq_def] at body
        simp only [_root_.Surface.Expr.k] at body
        split at body
        · cases body; exact ⟨rfl,rfl⟩
        · contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
