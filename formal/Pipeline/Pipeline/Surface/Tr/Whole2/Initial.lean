import Pipeline.Surface.Tr.Whole2.Layout

/-! Derive the #379 field obligations from checker-only literal sites.
The input order can differ from declaration order. -/

namespace Pipeline.Surface.Tr.Fragment.Whole2
open _root_.Surface TypedTLA
open Preservation MixedLayout Std.Do

def Ref.cx (r : Ref) (st : Check.St) : Cx :=
  { st, unit := r.unit, key := r.key, fn := r.decl.name.text, stack := [r.decl.name.text] }

def Ref.caller (r : Ref) (st : Check.St) : Cx := { r.cx st with self := some "self" }

inductive Literal (cx : Cx) : (k : Kind) → k.Data → SExpr → Prop where
  | number {sp : Span} {n : Int} (fits : i64 n = true) (read : cx.tyAtRec cx.unit sp = some .int) :
      Literal cx .int n (.mk (.int n) sp)
  | boolean {sp : Span} {b : Bool} (read : cx.tyAtRec cx.unit sp = some .bool) :
      Literal cx .bool b (.mk (.bool b) sp)

variable {cx : Cx} {σ : Kinds} {ks : List String} {p : Plan} {st : Check.St} {id : Nat}

private theorem Literal.term {k : Kind} {a : k.Data} {e : SExpr}
    (h : Literal cx k a e) (plain : NamedLt.Plain cx.st) (s : Schema) :
    ∃ t : Tm .empty (fun _ => none) k.target,
      value s true 1 [] (some k.sort) e = some (.scalar (k.scalar a)) ∧
      trDest 996 .empty (fun _ => none) cx k.check k.target e = .ok t ∧
      evalM elabCfg .empty (fun _ => none) t.e = .ok (k.encode a) := by
  cases h with
  | @number sp n fits read =>
    refine ⟨Tm.intLit n,?_,Capture.field_value 994 (Witness.Action.literal 993 n plain read),?_⟩
    · simp [value,checked,fits,Kind.scalar]
    · change (if i64 n then EvalRes.ok (.int n) else .err) = .ok (.int n)
      simp [fits]
  | @boolean sp b read =>
    refine ⟨Tm.boolLit b,rfl,?_,rfl⟩
    rw [trDest]
    erw [plain.want sp]
    change trAt 995 .empty (fun _ => none) cx .bool (.mk (.bool b) sp) = .ok (Tm.boolLit b)
    rw [trAt.eq_def]
    simp only [tr,plain.want]
    rfl

def Initial (p : Plan) (st : Check.St) (id : Nat) (σ : Kinds) (ks : List String) : Prop :=
  ∃ path gs sp outer, ∃ a : Assignment σ,
    p.init.decl.selfParam = none ∧ p.init.decl.params = [] ∧
    p.init.decl.body = .mk [] (.mk (.struct path [] gs none) sp) outer ∧
    (p.init.cx st).tyAtRec p.init.unit sp = some (.def_ id) ∧
    (IntLayout.names gs).Perm ks ∧
    ∀ r ∈ gs, ∃ e, r.2 = some e ∧ Literal (p.init.cx st) (σ r.1.text) (a r.1.text) e

theorem Initial.sound (h : Initial p st id σ ks) (plain : NamedLt.Plain st)
    (layout : MixedLayout.Layout σ ks p.layout (typeCx st p.init.unit) id) :
    ∃ i, stepActOf st (shape σ ks) p.init.resolved (fun _ => none) false = .ok i := by
  obtain ⟨path,gs,sp,outer,a,_,_,body,ty,order,values⟩ := h
  let cx := p.init.cx st
  let Δ : TyEnv := fun _ => none
  have l : MixedLayout.Layout σ ks p.layout cx id :=
    ⟨layout.unique,layout.declared,layout.slot,layout.clear,layout.room,layout.valid⟩
  have written : Written ks p.layout 1 996 [] cx Δ (fun _ => none) a gs := by
    refine ⟨order.nodup_iff.mpr layout.unique,fun _ mem => order.mem_iff.mp mem,?_⟩
    rintro ⟨x,v⟩ mem
    obtain ⟨e,eq,lit⟩ := values _ mem
    change v = some e at eq
    subst v
    obtain ⟨t,src,hit,run⟩ := lit.term plain p.layout
    refine .expression x e t src (fun Q => ?_) run
    rw [hit]; exact fun hp => hp
  obtain ⟨t,_,wp⟩ := construct_wp l written (fun _ mem => order.mem_iff.mpr mem)
    (sp := sp) ty (plain.want sp) path
  have hit := IntLayout.okOfWp wp
  refine ⟨Ta.ret t,?_⟩
  simp only [stepActOf,stepIn,Ref.resolved,Bool.false_eq_true,↓reduceIte,pure,Except.pure,
    Bind.bind,Except.bind,body]
  change trBlockA 1000 .empty Δ cx _ (Alg.act .empty (shape σ ks)) (Out.top (shape σ ks)) []
    (.mk (.struct path [] gs none) sp) = _
  rw [trBlockA.eq_def]
  change trA 999 .empty Δ cx _ (Alg.act .empty (shape σ ks)) (Out.top (shape σ ks))
    (.mk (.struct path [] gs none) sp) = _
  rw [trA.eq_def]
  dsimp only
  erw [hit]
  simp [Out.top,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

end Pipeline.Surface.Tr.Fragment.Whole2
