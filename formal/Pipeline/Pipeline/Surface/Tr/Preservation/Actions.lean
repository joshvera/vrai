import Pipeline.Surface.Tr.Preservation.Guards

/-!
# Experimental #249, guarded steps and ordered alternatives

For a singleton integer field, both representations must contain the
same sequence of integers. This rules out even extra ill-shaped results.
No prerequisite that the expansion is error-free or nonempty.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation
open _root_.Surface TypedTLA

def Same (key : String) (raw : Raw) (out : List Val × Bool) : Prop :=
  ∃ ns : List Int, raw.1 = ns.map (row key) ∧ out.1 = ns.map Val.int ∧ raw.2 = out.2

variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {e : SExpr}

theorem Same.append {x y : Raw} {a b : List Val × Bool}
    (hx : Same key x a) (hy : Same key y b) :
    Same key (combine x y) (a.1 ++ b.1, a.2 || b.2) := by
  obtain ⟨xs, r, t, u⟩ := hx
  obtain ⟨ys, q, v, w⟩ := hy
  exact ⟨xs ++ ys, by simp [combine,r,q], by simp [t,v], by simp [combine,u,w]⟩

/-- The indices are the remaining fuel at the block, not the size of
a branch list. Sibling alternatives use the same incoming environment. -/
inductive Body (id : Nat) (cx : Cx) (key : String) :
    Nat → Nat → List SStmt → SExpr → Prop
  | ret {d k e t sp} (p : _root_.Surface.Path) (x : Ident) (label : x.text = key)
      (hit : cx.tyAtRec cx.unit sp = some (.def_ id)) (num : Number id cx key d k e t) :
      Body id cx key (d+1) (k+6) [] (.mk (.struct p [] [(x, some e)] none) sp)
  | require {d k c t ss tail} (sp : Span) (test : Guard id cx key d k c t)
      (rest : Body id cx key d (k+1) ss tail) :
      Body id cx key d (k+2) (.require c sp :: ss) tail
  | block {d k ss tail} (sp outer : Span) (body : Body id cx key d k ss tail) :
      Body id cx key (d+1) (k+2) [] (.mk (.block (.mk ss tail sp)) outer)
  | any {d k : Nat} (sp : Span) (alts : List SExpr)
      (arms : ∀ a ∈ alts, Body id cx key d (k+1) [] a) :
      Body id cx key (d+1) (k+3) [] (.mk (.any [] (.arms alts)) sp)

def execute (s : Schema) (d : Nat) (key : String) (n : Int) (ss : List SStmt) (e : SExpr) :=
  statements s true (value s true d) (fun ρ => action s true d ρ e) (receiver key n) ss

abbrev blockTr (cx : Cx) (k : Nat) :=
  trBlockA k .empty Γ cx _ (Alg.act .empty .int) (Out.top .int)

abbrev stepTr (cx : Cx) (k : Nat) :=
  trA k .empty Γ cx _ (Alg.act .empty .int) (Out.top .int)

def Preserves (s : Schema) (srcFuel trFuel : Nat) (cx : Cx) (key : String)
    (ss : List SStmt) (e : SExpr) : Prop :=
  ∃ t : Step, blockTr cx trFuel ss e = .ok t ∧ ∀ n,
    Same key (execute s srcFuel key n ss e) (evalActionM elabCfg (targetEnv n) t.a)

theorem alternatives (alts : List SExpr)
    (arms : ∀ a ∈ alts, Preserves s d (k+1) cx key [] a) :
    ∃ ts : List Step, alts.mapM (stepTr cx k) = .ok ts ∧ ∀ n,
      Same key (alts.foldr (fun a r => combine (action s true d (receiver key n) a) r) ([], false))
        (evalActionsM elabCfg (targetEnv n) (Ta.branches ts).val) := by
  induction alts with
  | nil => exact ⟨[], rfl, fun _ => ⟨[],rfl,rfl,rfl⟩⟩
  | cons a rest ih =>
    obtain ⟨t, first, h⟩ := arms a (.head _)
    obtain ⟨ts, later, hs⟩ := ih (fun b mem => arms b (.tail _ mem))
    have front : stepTr cx k a = .ok t := by
      unfold blockTr at first
      rw [trBlockA.eq_def] at first
      exact first
    refine ⟨t :: ts, ?_, fun n => ?_⟩
    · rw [List.mapM_cons, front, later]; rfl
    · exact (h n).append (hs n)

theorem Body.preserves {ss} (h : Body id cx key d k ss e) (layout : Layout s id cx key) :
    Preserves s d k cx key ss e := by
  induction h with
  | @ret d k e t sp p x label hit num =>
    refine ⟨Ta.ret t, Witness.Action.return_field k p layout.target label hit
      (num.term layout), fun n => ?_⟩
    rcases (num.evaluate s n (some .int)).casesOf with ⟨v,w⟩ | ⟨i,v,w⟩
    · refine ⟨[], ?_⟩
      simp [execute, statements, action, value, buildRecord, layout.fields, List.lookup,
        label, v, Ta.ret, evalActionM, w]
    · refine ⟨[i], ?_⟩
      simp [execute, statements, action, value, buildRecord, layout.fields, List.lookup,
        label, v, Ta.ret, evalActionM, w, row]
  | @require d k c t ss tail sp test _ ih =>
    obtain ⟨a, trRest, rest⟩ := ih
    refine ⟨Ta.req t a, ?_, fun n => ?_⟩
    · unfold blockTr at *
      rw [trBlockA.eq_def]
      simp only [test.translate layout, trRest]
      rfl
    · have g := test.evaluate s n
      unfold execute
      rw [statements, Ta.req, evalActionM]
      generalize value s true d (receiver key n) (some .bool) c = v at g ⊢
      generalize evalM elabCfg .empty (targetEnv n) t.e = w at g ⊢
      cases g with
      | error => exact ⟨[],rfl,rfl,rfl⟩
      | ok b => cases b
                · exact ⟨[],rfl,rfl,rfl⟩
                · exact rest n
  | block _ _ _ ih =>
    obtain ⟨a, trBody, body⟩ := ih
    refine ⟨a, ?_, body⟩
    unfold blockTr
    rw [trBlockA.eq_def]
    simp only [trA.eq_def]
    exact trBody
  | any sp alts _ ih =>
    obtain ⟨ts, trArms, results⟩ := alternatives alts ih
    refine ⟨Ta.any ts, ?_, results⟩
    unfold blockTr
    rw [trBlockA.eq_def]
    simp only [trA.eq_def, trAny.eq_def]
    unfold stepTr at trArms
    rw [trArms]
    rfl

end Pipeline.Surface.Tr.Fragment.Preservation
