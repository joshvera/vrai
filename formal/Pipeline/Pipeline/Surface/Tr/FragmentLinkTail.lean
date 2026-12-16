import Pipeline.Surface.Tr.FragmentFlagGuards

/-! # Experimental F0019 / #248, connectives after Boolean bindings -/

namespace Pipeline.Surface.Tr.Fragment.LinkTail
open _root_.Surface Mixed LocalTail Sequential

/-- Ordinary and flattened traces share the same syntax. Left conjunctions
skip their root. Equality probes even grouped local names before deciding
which operand goes first. Independent inference supplies the depth bound. -/
inductive Formula (xs : List String) : SExpr → Writes → Writes → Nat → Prop where
  | path (r : LocalRef) (hit : r.use.text ∈ xs) :
      Formula xs r.name ⟨[(r.ref,.flag)],r.names⟩ ⟨[(r.ref,.flag)],r.names⟩ 1
  | lit (b : Bool) (sp : Span) :
      Formula xs (.mk (.bool b) sp) ⟨[(sp,.flag)],[]⟩ ⟨[(sp,.flag)],[]⟩ 1
  | neg {e w f n} (sp : Span) (inner : Formula xs e w f n) :
      Formula xs (.mk (.unary .not e) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1)
  | group {e w f n} (sp body : Span) (inner : Formula xs e w f n) :
      Formula xs (.mk (.block (.mk [] e body)) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1)
  | equal {l r u v lf rf a b} (sp : Span)
      (left : Formula xs l u lf a) (right : Formula xs r v rf b) :
      Formula xs (.mk (.binary .eq l r) sp)
        ((Wrapped.order 16 l r u v).mark sp .flag) ((Wrapped.order 16 l r u v).mark sp .flag) (max a b + 1)
  | conj {l r u v lf rf a b} (sp : Span)
      (left : Formula xs l u lf a) (right : Formula xs r v rf b) :
      Formula xs (.mk (.binary .and l r) sp)
        ((lf.thenWrite v).mark sp .flag) (lf.thenWrite v) (max a b + 1)

/-- The initializer sees the incoming names. Its binder enters only
the suffix. Instantiating the limit with True keeps depth out of coverage. -/
inductive Suffix (limit : Nat → Prop) : List String → List SStmt → SExpr → Writes → Prop where
  | done {xs e w f n} (tail : Formula xs e w f n) (bound : limit n) : Suffix limit xs [] e w
  | step (b : Sequential.Binding) {xs ss e u v f n} (init : Formula xs b.value u f n) (bound : limit n)
      (rest : Suffix limit (b.binder.text :: xs) ss e v) :
      Suffix limit xs (b.stmt :: ss) e (u.thenWrite v)

/-- Keep every previous block. The new case uses the original integer
prefix and first Boolean initializer, then allows a formula at each use. -/
inductive Tree : List String → List SStmt → SExpr → Writes → Prop where
  | previous {ns ss e w} (old : FlagTail.Tree ns ss e w) : Tree ns ss e w
  | step (b : Sequential.Binding) {ns ss e u v f n}
      (anchor : Scope.Anchor ns b.value) (init : Scope.Number Scope.syntaxRule b.value u f n)
      (rest : Tree (b.binder.text :: ns) ss e v) : Tree ns (b.stmt :: ss) e (u.thenWrite v)
  | start (b : Sequential.Binding) {ns ss e u v f n}
      (init : BoolTail.Formula ns Scope.syntaxRule b.value u f n)
      (rest : Suffix (fun _ => True) [b.binder.text] ss e v) :
      Tree ns (b.stmt :: ss) e (u.thenWrite v)

inductive Checked (s : Schema) (h : Header) : List String → List SStmt → SExpr → Writes → Prop where
  | previous {ns ss e w} (old : FlagTail.Checked s h ns ss e w) : Checked s h ns ss e w
  | step (b : Sequential.Binding) {ns ss e u v f n}
      (init : Scope.Number (Scope.resolved s h ns) b.value u f n) (small : n ≤ 16)
      (rest : Checked s h (b.binder.text :: ns) ss e v) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v)
  | start (b : Sequential.Binding) {ns ss e u v f n}
      (init : BoolTail.Formula ns (Scope.resolved s h ns) b.value u f n) (small : n ≤ 16)
      (rest : Suffix (· ≤ 16) [b.binder.text] ss e v) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v)

variable {s : Schema} {h : Header} {ns xs : List String} {ss : List SStmt} {e : SExpr}
  {w f : Writes} {n : Nat} {p : Span}

theorem Formula.depth (tree : Formula xs e w f n) {d action want t env self}
    (run : expr s self d env action want e = some t) : n ≤ d := by
  induction tree generalizing d action want t with
  | path | lit => cases d <;> first | contradiction | omega
  | neg _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,_⟩ := run
      exact Nat.succ_le_succ (ih sub)
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at run
      obtain ⟨_,⟨_,sub,_⟩,_⟩ := run
      exact Nat.succ_le_succ (ih sub)
  | equal _ _ _ il ir | conj _ _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_⟩ := LocalTail.split run
      have a := il l
      have b := ir r
      omega

theorem Suffix.derive (tree : Suffix (fun _ => True) xs ss e w) {d action want sizes t env self}
    (lim : d ≤ 16) (run : scanAt d s self env action want sizes ss e = some t) :
    ss.length + (sizes.map (·.nodes)).sum ≤ t.size.nodes ∧ Suffix (· ≤ 16) xs ss e w := by
  induction tree generalizing env sizes with
  | done tail =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    exact ⟨by simp [node]; omega,.done tail (Nat.le_trans (tail.depth last) lim)⟩
  | step b init _ _ ih =>
    obtain ⟨_,val,rest⟩ := scanAt_step b run
    obtain ⟨len,next⟩ := ih rest
    refine ⟨?_,.step b init (Nat.le_trans (init.depth val) lim) next⟩
    simp only [node,List.map_cons,List.sum_cons,List.length_cons] at len ⊢
    omega

theorem Tree.derive (tree : Tree ns ss e w) {d action want sizes t env}
    (lim : d ≤ 16) (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (run : scanAt d s h.1.isSome env action want sizes ss e = some t) :
    ss.length + (sizes.map (·.nodes)).sum ≤ t.size.nodes ∧
    ∀ label, s.fields = [(label,.int)] → env = locals h ns → Checked s h ns ss e w := by
  induction tree generalizing env sizes with
  | previous old =>
    obtain ⟨len,build⟩ := old.derive lim placed sig kind run
    exact ⟨len,fun label fields eq => .previous (build label fields eq)⟩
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
  | start b tree more =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨len,next⟩ := more.derive lim rest
    refine ⟨?_,?_⟩
    · simp only [node,List.map_cons,List.sum_cons,List.length_cons] at len ⊢
      omega
    intro label fields same
    rw [same] at init
    obtain ⟨small,formula⟩ := tree.derive placed sig kind fields init
    exact .start b formula (Nat.le_trans small lim) next

theorem Formula.ranges (tree : Formula xs e w f n) (loc : Syntax.Located p e) :
    Fits e.sp w ∧ Fits e.sp f := by
  induction tree generalizing p with
  | path r hit =>
    have a := (FlagTail.Use.path r hit).ranges loc
    exact ⟨a,a⟩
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
    have fit := (Wrapped.fits_order (depth := 16) loc (il l).1 (ir r).1 .flag).1
    exact ⟨fit,fit⟩
  | conj _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (pair_fit loc (il l).2 (ir r).1 .flag).2
    exact ⟨fit,LocalTail.drop fit⟩

theorem Suffix.ranges {level limit} (tree : Suffix limit xs ss e w)
    (loc : Syntax.SuffixAt level p ss e) : Fits p w := by
  induction tree generalizing p with
  | done tail => exact widen (tail.ranges loc.nil).1 (within loc.nil)
  | step b init _ _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (init.ranges l).1.concat (ih r) (within l) sub sep

theorem Tree.ranges {level} (tree : Tree ns ss e w) (loc : Syntax.SuffixAt level p ss e) : Fits p w := by
  induction tree generalizing p with
  | previous old => exact old.ranges loc
  | step b _ init _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (init.ranges l).1.concat (ih r) (within l) sub sep
  | start b init more =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (init.ranges l).1.concat (more.ranges r) (within l) sub sep

end Pipeline.Surface.Tr.Fragment.LinkTail
