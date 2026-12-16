import Pipeline.Surface.Tr.FragmentScopeTr

/-! # Experimental F0019 / #248, Boolean tails in an integer scope -/

namespace Pipeline.Surface.Tr.Fragment.BoolTail
open _root_.Surface Mixed LocalTail Sequential

/-- The second trace is used when a surrounding conjunction descends
through this left child, skipping the intermediate conjunction root. -/
inductive Formula (ns : List String) (rule : Scope.Rule) : SExpr → Writes → Writes → Nat → Prop where
  | test {e w n} (cmp : Scope.Test ns rule e w n) : Formula ns rule e w w n
  | lit (b : Bool) (sp : Span) :
      Formula ns rule (.mk (.bool b) sp) ⟨[(sp,.flag)],[]⟩ ⟨[(sp,.flag)],[]⟩ 1
  | neg {e w f n} (sp : Span) (inner : Formula ns rule e w f n) :
      Formula ns rule (.mk (.unary .not e) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1)
  | group {e w f n} (sp body : Span) (inner : Formula ns rule e w f n) :
      Formula ns rule (.mk (.block (.mk [] e body)) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1)
  | equal {l r u v lf rf a b} (sp : Span)
      (left : Formula ns rule l u lf a) (right : Formula ns rule r v rf b) :
      Formula ns rule (.mk (.binary .eq l r) sp)
        ((u.thenWrite v).mark sp .flag) ((u.thenWrite v).mark sp .flag) (max a b + 1)
  | conj {l r u v lf rf a b} (sp : Span)
      (left : Formula ns rule l u lf a) (right : Formula ns rule r v rf b) :
      Formula ns rule (.mk (.binary .and l r) sp)
        ((lf.thenWrite v).mark sp .flag) (lf.thenWrite v) (max a b + 1)

/-- Only the syntax rule and the lexical integer anchor are required
of the caller. Resolution, depths and both traces follow from inference. -/
inductive Tree : List String → List SStmt → SExpr → Writes → Prop where
  | done {ns e w f n} (tail : Formula ns Scope.syntaxRule e w f n) : Tree ns [] e w
  | step (b : Sequential.Binding) {ns ss e u v f n}
      (anchor : Scope.Anchor ns b.value) (tree : Scope.Number Scope.syntaxRule b.value u f n)
      (rest : Tree (b.binder.text :: ns) ss e v) : Tree ns (b.stmt :: ss) e (u.thenWrite v)

inductive Checked (s : Schema) (h : Header) : List String → List SStmt → SExpr → Writes → Prop where
  | done {ns e w f n} (tail : Formula ns (Scope.resolved s h ns) e w f n) (small : n ≤ 16) :
      Checked s h ns [] e w
  | step (b : Sequential.Binding) {ns ss e u v f n}
      (tree : Scope.Number (Scope.resolved s h ns) b.value u f n) (small : n ≤ 16)
      (rest : Checked s h (b.binder.text :: ns) ss e v) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v)

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e : SExpr}
  {w f : Writes} {n : Nat} {p : Span} {rule : Scope.Rule}

theorem previous (tree : Scope.Tree ns ss e w) : Tree ns ss e w := by
  induction tree with
  | done cmp => exact .done (.test cmp)
  | step b anchor init _ ih => exact .step b anchor init ih

theorem Formula.derive (tree : Formula ns Scope.syntaxRule e w f n) {d action want t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : expr s h.1.isSome d (locals h ns) action want e = some t) :
    n ≤ d ∧ Formula ns (Scope.resolved s h ns) e w f n := by
  induction tree generalizing d action want t with
  | test cmp =>
    cases d with
    | zero => contradiction
    | succ d =>
      cases cmp with
      | compare sp cmp left right =>
        obtain ⟨i,j,_,_,l,r,ok⟩ := LocalTail.split run
        obtain ⟨a,li,bl⟩ := left.derive placed sig kind fields l
        obtain ⟨b,rj,br⟩ := right.derive placed sig kind fields r
        have same := agree ok
        have lhs : i.ty = .int := by
          rcases cmp with rfl | ⟨_,anchor⟩
          · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
            cases il : i.ty <;> rw [il] at ret <;> first | rfl | contradiction
          · exact anchor.elim li (fun hit => same.mpr (rj hit))
        exact ⟨by omega,.test (.compare sp cmp (bl lhs) (br (same.mp lhs)))⟩
  | lit =>
    cases d with
    | zero => contradiction
    | succ => exact ⟨Nat.succ_pos _,.lit _ _⟩
  | neg sp _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,_⟩ := run
      exact ⟨Nat.succ_le_succ (ih sub).1,.neg sp (ih sub).2⟩
  | group sp body _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at run
      obtain ⟨_,⟨_,sub,_⟩,_⟩ := run
      exact ⟨Nat.succ_le_succ (ih sub).1,.group sp body (ih sub).2⟩
  | equal sp _ _ il ir | conj sp _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_⟩ := LocalTail.split run
      obtain ⟨a,left⟩ := il l
      obtain ⟨b,right⟩ := ir r
      refine ⟨by omega,?_⟩
      first | exact .equal sp left right | exact .conj sp left right

/-- Carry the size estimate through the same induction as lexical
resolution. Only the latter needs the scalar layout and local sorts. -/
theorem Tree.derive (tree : Tree ns ss e w) {d action want sizes t env}
    (lim : d ≤ 16) (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (run : scanAt d s h.1.isSome env action want sizes ss e = some t) :
    ss.length + (sizes.map (·.nodes)).sum ≤ t.size.nodes ∧
    ∀ label, s.fields = [(label,.int)] → env = locals h ns → Checked s h ns ss e w := by
  induction tree generalizing env sizes with
  | done tail =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    refine ⟨by simp [node]; omega,?_⟩
    intro label fields same
    rw [same] at last
    obtain ⟨small,test⟩ := tail.derive placed sig kind fields last
    exact .done test (Nat.le_trans small lim)
  | step b anchor tree _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨len,next⟩ := ih rest
    refine ⟨?_,?_⟩
    · simp only [node,List.map_cons,List.sum_cons,List.length_cons] at len ⊢
      omega
    intro label fields same
    rw [same] at init
    obtain ⟨small,ty,build⟩ := tree.derive placed sig kind fields init
    exact .step b (build (ty anchor)) (Nat.le_trans small lim)
      (next label fields (by rw [same,ty anchor]; rfl))

theorem Formula.ranges (tree : Formula ns rule e w f n) (loc : Syntax.Located p e) :
    Fits e.sp w ∧ Fits e.sp f := by
  induction tree generalizing p with
  | test cmp => exact ⟨cmp.ranges loc,cmp.ranges loc⟩
  | lit =>
    have fit := Mixed.atom loc.span.2.1 .flag
    exact ⟨⟨fit,by simp [LocalRange]⟩,⟨fit,by simp [LocalRange]⟩⟩
  | @neg e _ _ _ sp _ ih =>
    cases e
    have a := (ih loc.unary).1
    have b := loc.tight.unary.span
    have fit := And.intro (enclose (mark := .flag) a.1 b (.inl loc.unary_start)) (widen a b).2
    exact ⟨fit,fit⟩
  | @group e _ _ _ sp _ _ ih =>
    cases e
    have a := (ih loc.group).1
    have b := loc.tight.group.span
    have fit := And.intro (enclose (mark := .flag) a.1 b (.inr loc.group_end)) (widen a b).2
    exact ⟨fit,fit⟩
  | equal _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (pair_fit loc (il l).1 (ir r).1 .flag).2
    exact ⟨fit,fit⟩
  | conj _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (pair_fit loc (il l).2 (ir r).1 .flag).2
    exact ⟨fit,LocalTail.drop fit⟩

theorem Tree.ranges {level} (tree : Tree ns ss e w) (loc : Syntax.SuffixAt level p ss e) : Fits p w := by
  induction tree generalizing p with
  | done tail => exact widen (tail.ranges loc.nil).1 (within loc.nil)
  | step b _ init _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (init.ranges l).1.concat (ih r) (within l) sub sep

end Pipeline.Surface.Tr.Fragment.BoolTail
