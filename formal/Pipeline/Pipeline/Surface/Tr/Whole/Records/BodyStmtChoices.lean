import Pipeline.Surface.Tr.Fuel
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRhs
import Pipeline.Surface.Tr.Whole.Records.BodyStmtConstants

/-! F0019, #440. A map draw has two value children and, only when
enumeration succeeds, one smaller visit to the value set. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Picks
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned AtTypeScan PicksScan RequestRoots)
open BodyLimits.Failure (expected expectedSucc immediate)
open Front (lay layDepth)

variable {st b z u : St} {rs : RequestRoots st} {Γ Δ : TyEnv} {c : Cx} {Φ : FnTyEnv}
  {w : Option Check.Ty} {v : V} {d n j : Nat} {e keys vals : SExpr} {κ υ : Ty}

theorem Operand.lastVisit (input : Operand c Γ d b e w v u n υ)
    (ext : Preserves c Γ Δ) (scan : AtTypeScan 1000 (scanCx c) (j+1) e) :
    Operand c Δ d b e w v u j υ := by
  obtain ⟨a,read,comp,_⟩ := TypeWrite.agreement input.run input.frame.recording input.slot
  have layout : lay c.st layDepth a = some (.set υ) :=
    (BodyExpr.compatibleLayout comp).trans input.layout
  have slow : immediate (scanCx c) e = false := by
    have hit : BodyLimits.typed (scanCx c) e.sp = some a := read
    unfold immediate
    rw [hit]
    split <;> try rfl
    all_goals
      rename_i h _
      cases h
      rw [show layDepth = (layDepth-1)+1 from rfl,lay.eq_def] at layout
      dsimp only at layout
      split at layout <;> simp at layout
  have reduce (cx : BodyLimits.ScanCx) (eq : cx.toCx = scanCx c)
      (ok : expected 1000 cx (j+1) e = .ok ()) :
      BodyLimits.Failure.visit 1000 cx j (.value e) = .ok () := by
    rw [expectedSucc,eq,slow] at ok
    exact ok
  exact ⟨input.frame.preserve ext,input.run,input.slot,reduce _ rfl scan,input.layout⟩

/-- Keep the actual enclosing statement, including the pre-annotation
state, so these visits cannot be instantiated from a replay. -/
inductive DrawRun (rs : RequestRoots st) (Γ : TyEnv) (c : Cx) (n : Nat) :
    Nat → St → SExpr → Option Check.Ty → Prop where
  | checked {d b ann s xs tail w z v u t x one path pat pos fn arg sp}
      (here : StmtReached rs true (d+1) b (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
        (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none arg]) sp) s :: xs) tail n Γ c)
      (name : one.text = "one_of") (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,z))
      (run : (Check.exprAt d arg (w.map Check.Ty.set)).run z = .ok (v,u))
      (set : v.ty = .set t) : DrawRun rs Γ c n d z arg (w.map Check.Ty.set)

inductive Visit (rs : RequestRoots st) (c : Cx) :
    TyEnv → Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | plain {Γ n d z e w : _} (source : DrawRun rs Γ c n d z e w) (simple : ¬ ∃ k r, Maps e k r) :
      Visit rs c Γ d z e w n
  | key {Γ n d z e w keys vals : _} (source : DrawRun rs Γ c n (d+4) z e w) (shape : Maps e keys vals) :
      Visit rs c Γ d z keys none (n-1)
  | value {Γ Δ n d z e w keys vals p m j : _} (source : DrawRun rs Γ c n (d+4) z e w) (shape : Maps e keys vals)
      (key : (Check.exprAt d keys none).run z = .ok (p,m))
      (ext : Preserves c Γ Δ) (le : j ≤ n-1) :
      Visit rs c Δ d m vals none j

def Expressions (rs : RequestRoots st) (Φ : FnTyEnv) : Prop :=
  ∀ {c Γ d b e w v u n τ}, Visit rs c Γ d b e w n → Operand c Γ d b e w v u n τ →
    (∃ a, tr n Φ Γ c e = .ok ⟨.set τ,a⟩) ∧ ∃ a, trAt (n+1) Φ Γ c (.set τ) e = .ok a

/-- Expression semantics at the checked key occurrence. A free
variable and an empty literal are handled without this hypothesis. -/
def KeyObservations (rs : RequestRoots st) (Φ : FnTyEnv) : Prop :=
  ∀ {Γ c n d z e w keys vals p m κ}, DrawRun rs Γ c n (d+4) z e w → Maps e keys vals →
    PicksScan (scanCx c) n keys vals → Operand c Γ d z keys none p m (n-1) κ →
    ∀ dom : Tm Φ Γ (.set κ), tr (n-1) Φ Γ c keys = .ok ⟨.set κ,dom⟩ →
    dom.e ≠ .setEmpty → (∀ x, dom.e ≠ .var x) → Observed c keys dom

def PlainRange (c : Cx) (keys : SExpr) : Prop :=
  ∃ l h incl s, keys = .mk (.range l h incl) s ∧ c.wantAtRec c.unit s = none

def PlainSet (c : Cx) (keys : SExpr) (κ : Ty) : Prop :=
  ∃ es s, keys = .mk (.set es) s ∧ c.wantAtRec c.unit s = none ∧ c.tyAt s = .ok (.set κ)

def PlainConstant (c : Cx) (keys : SExpr) : Prop :=
  ∃ k s sp key, keys = .mk k s ∧ ConstantPath k sp ∧ c.wantAtRec c.unit s = none ∧
    c.resAtRec c.unit sp = some (.const key)

/-- Plain ranges, set literals and constants need only their child observations.
Keep the committed visit and scanner result available in every case. -/
structure KeyChildren (rs : RequestRoots st) (Φ : FnTyEnv) : Prop where
  bounds : ∀ {Γ c n d z e w l h incl s vals p m κ},
    DrawRun rs Γ c n (d+4) z e w → Maps e (.mk (.range l h incl) s) vals →
    PicksScan (scanCx c) n (.mk (.range l h incl) s) vals →
    Operand c Γ d z (.mk (.range l h incl) s) none p m (n-1) κ →
    c.wantAtRec c.unit s = none → Bounds Φ Γ c (n-1-1) l h
  literal : ∀ {Γ c n d z e w es s vals p m κ},
    DrawRun rs Γ c n (d+4) z e w → Maps e (.mk (.set es) s) vals →
    PicksScan (scanCx c) n (.mk (.set es) s) vals →
    Operand c Γ d z (.mk (.set es) s) none p m (n-1) κ →
    c.wantAtRec c.unit s = none → c.tyAt s = .ok (.set κ) → SetChildren Φ Γ c κ (n-1-1) es
  constant : ∀ {Γ c n d z e w k s vals p m κ sp key},
    DrawRun rs Γ c n (d+4) z e w → Maps e (.mk k s) vals →
    PicksScan (scanCx c) n (.mk k s) vals →
    Operand c Γ d z (.mk k s) none p m (n-1) κ →
    ConstantPath k sp → c.wantAtRec c.unit s = none → c.resAtRec c.unit sp = some (.const key) →
    ConstantValues Φ Γ c κ s key (n-1-2)
  other : ∀ {Γ c n d z e w keys vals p m κ}, DrawRun rs Γ c n (d+4) z e w → Maps e keys vals →
    PicksScan (scanCx c) n keys vals → Operand c Γ d z keys none p m (n-1) κ →
    ¬ PlainRange c keys → ¬ PlainSet c keys κ → ¬ PlainConstant c keys →
    ∀ dom : Tm Φ Γ (.set κ), tr (n-1) Φ Γ c keys = .ok ⟨.set κ,dom⟩ →
    dom.e ≠ .setEmpty → (∀ x, dom.e ≠ .var x) → Observed c keys dom

theorem observations (children : KeyChildren rs Φ) : KeyObservations rs Φ := by
  intro Γ c n d z e w keys vals p m κ source shape seen input dom term nonempty closed
  by_cases range : PlainRange c keys
  · obtain ⟨l,h,incl,s,rfl,plain⟩ := range
    exact rangeTranslation input plain term (children.bounds source shape seen input plain)
  by_cases literal : PlainSet c keys κ
  · obtain ⟨es,s,rfl,plain,layout⟩ := literal
    exact literalTranslation input plain layout term
      (children.literal source shape seen input plain layout)
  by_cases named : PlainConstant c keys
  · obtain ⟨k,s,sp,key,rfl,path,plain,read⟩ := named
    exact constantTranslation input path plain read term
      (children.constant source shape seen input path plain read)
  exact children.other source shape seen input range literal named dom term nonempty closed

theorem terms {p m q a} (expr : Expressions rs Φ) (observe : KeyObservations rs Φ)
    (source : DrawRun rs Γ c n (d+4) z e w) (shape : Maps e keys vals)
    (seen : PicksScan (scanCx c) n keys vals)
    (left : Operand c Γ d z keys none p m (n-1) κ)
    (right : Operand c Γ d m vals none q a (n-1) υ) :
    Terms Φ Γ c n keys vals (.map κ υ) := by
  obtain ⟨dom,hk⟩ := (expr (.key source shape) left).1
  obtain ⟨ran,hv⟩ := (expr (.value source shape left.run (fun _ _ => rfl) (by omega)) right).1
  refine ⟨κ,υ,dom,ran,rfl,hk,hv,?_⟩
  intro ks closed
  by_cases nil : ks = []
  · subst ks
    exact ⟨left.room,trivial⟩
  have obs : Observed c keys dom := by
    by_cases empty : dom.e = .setEmpty
    · exact observedEmpty empty
    by_cases free : ∃ x, dom.e = .var x
    · obtain ⟨_,eq⟩ := free
      exact observedVariable eq
    exact observe source shape seen left dom hk empty (fun x eq => free ⟨x,eq⟩)
  obtain ⟨count,hit,le⟩ := count seen obs closed nil
  obtain ⟨room,last⟩ := scannedCount seen hit
  have fresh : ∀ i, pick c i ∉ c.live := by
    cases source with
    | checked here _ _ _ _ => exact here.path.pickFresh
  have pos := List.length_pos_iff.mpr nil
  refine ⟨by omega,repeated fresh (by simp; omega) ?_⟩
  intro Δ ext j enough
  rw [List.length_range] at enough
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show n-1-count ≠ 0 by omega)
  have scan := last (by omega)
  rw [eq] at scan
  obtain ⟨t,ok⟩ := (expr (.value source shape left.run ext (by omega))
    (right.lastVisit ext scan)).2
  exact ⟨t,Fuel.atType (by omega) ok⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Picks
