import Pipeline.Surface.Tr.Whole.Records.BodyExprProjection

/-! F0019, #440. Collection literals checked in source order with
separate expectations for each map key and value. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open Front (lay layAll layDepth)

variable {st b z : St} {d n i : Nat} {v : V} {w : Option Check.Ty}
  {sp : Span} {xs : List (SExpr × SExpr)}

private theorem siblingBoth (st : St) (n : Nat) :
    (∀ t, lay st n (Check.siblingTy t) = lay st n t) ∧
    (∀ ts, layAll st n (ts.map Check.siblingTy) = layAll st n ts) := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨single,many⟩ := ih
    constructor
    · intro t
      cases t <;> try rfl
      all_goals simp only [Check.siblingTy,lay,single,many]
    · intro ts
      cases ts with
      | nil => rfl
      | cons => rw [List.map_cons,layAll,layAll,single,many]

theorem siblingLayout {t : Check.Ty} :
    lay st n (Check.siblingTy t) = lay st n t := (siblingBoth st n).1 _

theorem joinLayout {t : Check.Ty} {ts} :
    lay st n (Check.joinSiblings t ts) = lay st n t := by
  unfold Check.joinSiblings
  split
  · rfl
  · exact siblingLayout

abbrev MapWants := Option Check.Ty × Option Check.Ty

def mapWants : Option Check.Ty → MapWants
  | some (.map k v) => (some k,some v)
  | _ => (none,none)

def inferred (w : Option Check.Ty) (v : V) : Check.Ty :=
  w.getD (Check.siblingTy v.ty)

private def mapLoop (d : Nat) (xs : List (SExpr × SExpr))
    (w : Option Check.Ty) (kw vw : Option Check.Ty) (out : List (V × V))
    (sp : Span) : Check.M V := do
  let mut kt := kw
  let mut vt := vw
  let mut out := out
  for (k,v) in xs do
    let kv ← Check.exprAt d k kt
    let vv ← Check.exprAt d v vt
    kt := kt.orElse fun _ => some (Check.siblingTy kv.ty)
    vt := vt.orElse fun _ => some (Check.siblingTy vv.ty)
    out := out ++ [(kv,vv)]
  match out.head?, w with
  | some (k,v), none =>
    return { ty := .map
                   (Check.joinSiblings k.ty (out.map (·.1.ty)))
                   (Check.joinSiblings v.ty (out.map (·.2.ty))) }
  | _, _ => match kt, vt with
    | some k, some v => return { ty := .map k v }
    | _, _ => Check.err sp "internal: a map literal without pairs or a type"

private theorem mapStart
    (run : (Check.exprBodyAt (d+1) (.mk (.map xs) sp) w).run b = .ok (v,z)) :
    (mapLoop d xs w (mapWants w).1 (mapWants w).2 [] sp).run b = .ok (v,z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  exact run

/-- Both expectations are fixed after the first entry. The type used
for the result can be a sibling join, so compare layouts at every depth. -/
def LayoutEq (a b : Check.Ty) : Prop := ∀ st n, lay st n a = lay st n b

theorem inferredLayout {e : SExpr} (run : (Check.exprAt d e w).run b = .ok (v,z)) :
    LayoutEq v.ty (inferred w v) := by
  intro st n
  cases w with
  | none => exact siblingLayout.symm
  | some t =>
    obtain ⟨_,_,_,_,trace⟩ := traceExpr run
    exact trace.expectedLayout

inductive Rows (d : Nat) (kt vt : Check.Ty) :
    St → List (SExpr × SExpr) → Option Check.Ty → Option Check.Ty → St → Prop where
  | nil {s kw vw} : Rows d kt vt s [] kw vw s
  | cons {b a u z k x xs kw vw kv xv}
      (key : (Check.exprAt d k kw).run b = .ok (kv,a))
      (value : (Check.exprAt d x vw).run a = .ok (xv,u))
      (keyTy : LayoutEq kv.ty kt) (valueTy : LayoutEq xv.ty vt)
      (tail : Rows d kt vt u xs (some (inferred kw kv)) (some (inferred vw xv)) z) :
      Rows d kt vt b ((k,x)::xs) kw vw z

private theorem mapCons {k x kw vw out}
    (run : (mapLoop d ((k,x)::xs) w kw vw out sp).run b = .ok (v,z)) :
    ∃ kv a xv u, (Check.exprAt d k kw).run b = .ok (kv,a) ∧
      (Check.exprAt d x vw).run a = .ok (xv,u) ∧
      (mapLoop d xs w (some (inferred kw kv)) (some (inferred vw xv))
        (out ++ [(kv,xv)]) sp).run u = .ok (v,z) := by
  unfold mapLoop at *
  simp only [List.forIn_cons,bind_assoc,pure_bind] at run
  obtain ⟨_,_,key,rest⟩ := bindRun run
  obtain ⟨_,_,value,tail⟩ := bindRun rest
  refine ⟨_,_,_,_,key,value,?_⟩
  cases kw <;> cases vw <;> exact tail

private theorem remainingRows {kt vt : Check.Ty} {out : List (V × V)}
    (nonempty : out ≠ []) (head : ∀ p, out.head? = some p → w = none →
      kt = Check.siblingTy p.1.ty ∧ vt = Check.siblingTy p.2.ty)
    (run : (mapLoop d xs w (some kt) (some vt) out sp).run b = .ok (v,z)) :
    ∃ k t, v.ty = .map k t ∧ LayoutEq kt k ∧ LayoutEq vt t ∧
      Rows d k t b xs (some kt) (some vt) z := by
  induction xs generalizing b out with
  | nil =>
    simp only [mapLoop,List.forIn_nil,pure_bind] at run
    split at run
    · rename_i hit
      obtain ⟨rfl,rfl⟩ := head _ hit rfl
      cases run
      exact ⟨_,_,rfl,fun _ _ => siblingLayout.trans joinLayout.symm,
        fun _ _ => siblingLayout.trans joinLayout.symm,.nil⟩
    · cases run
      exact ⟨_,_,rfl,fun _ _ => rfl,fun _ _ => rfl,.nil⟩
  | cons pair xs ih =>
    obtain ⟨k,x⟩ := pair
    obtain ⟨kv,a,xv,u,key,value,tail⟩ := mapCons run
    have more : ∀ p, (out ++ [(kv,xv)]).head? = some p → w = none →
        kt = Check.siblingTy p.1.ty ∧ vt = Check.siblingTy p.2.ty := by
      intro p hit none
      cases out with
      | cons => exact head p hit none
      | nil => contradiction
    obtain ⟨k',t',ty,keys,values,rest⟩ := ih (by simp) more tail
    exact ⟨_,_,ty,keys,values,.cons key value
      (fun c n => (inferredLayout key c n).trans (keys c n))
      (fun c n => (inferredLayout value c n).trans (values c n)) rest⟩

theorem mapRun (run : (Check.exprBodyAt (d+1) (.mk (.map xs) sp) w).run b = .ok (v,z)) :
    ∃ k t, v.ty = .map k t ∧ Rows d k t b xs (mapWants w).1 (mapWants w).2 z := by
  have loop := mapStart run
  cases xs with
  | nil =>
    simp only [mapLoop,List.forIn_nil,pure_bind,List.head?_nil] at loop
    split at loop
    · cases loop; exact ⟨_,_,rfl,.nil⟩
    · contradiction
  | cons pair xs =>
    obtain ⟨k,x⟩ := pair
    obtain ⟨kv,a,xv,u,key,value,tail⟩ := mapCons loop
    obtain ⟨_,_,ty,keys,values,rest⟩ := remainingRows (by simp)
      (by intro p hit none; cases hit; subst w; exact ⟨rfl,rfl⟩) tail
    exact ⟨_,_,ty,.cons key value
      (fun c n => (inferredLayout key c n).trans (keys c n))
      (fun c n => (inferredLayout value c n).trans (values c n)) rest⟩

theorem mapLayout {k t : Check.Ty} {τ}
    (h : lay st layDepth (.map k t) = some τ) :
    ∃ κ υ, τ = .map κ υ ∧ lay st layDepth k = some κ ∧ lay st layDepth t = some υ := by
  rw [show layDepth = (layDepth-1)+1 from rfl,lay] at h
  cases key : lay st (layDepth-1) k with
  | none => rw [key] at h; contradiction
  | some κ =>
    rw [key] at h
    cases val : lay st (layDepth-1) t with
    | none => rw [val] at h; contradiction
    | some υ =>
      rw [val] at h
      cases h
      exact ⟨κ,υ,rfl,layoutMore (Nat.sub_le ..) key,layoutMore (Nat.sub_le ..) val⟩

/-- The index is the row's position in source order. The key check
feeds the value check, which in turn feeds the next row. -/
inductive RowPosition (d : Nat) :
    St → List (SExpr × SExpr) → Option Check.Ty → Option Check.Ty →
    Nat → St → SExpr → Option Check.Ty → Prop where
  | key {b k x xs kw vw} : RowPosition d b ((k,x)::xs) kw vw 0 b k kw
  | value {b k x xs kw vw kv a} (key : (Check.exprAt d k kw).run b = .ok (kv,a)) :
      RowPosition d b ((k,x)::xs) kw vw 0 a x vw
  | later {b k x xs kw vw kv a xv u j s e w}
      (key : (Check.exprAt d k kw).run b = .ok (kv,a))
      (value : (Check.exprAt d x vw).run a = .ok (xv,u))
      (pos : RowPosition d u xs (some (inferred kw kv)) (some (inferred vw xv)) j s e w) :
      RowPosition d b ((k,x)::xs) kw vw (j+1) s e w

/-- A checked child passed through trAt. Its final index is the
budget for trAt, before any shortcut for a fixed-width literal. -/
inductive Slot :
    Nat → St → ExprKind → Option Check.Ty → Nat →
    Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | entry {d b xs w n j s e t}
      (pos : RowPosition d b xs (mapWants w).1 (mapWants w).2 j s e t) :
      Slot (d+3) b (.map xs) w n d s e t (n-1-j)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
