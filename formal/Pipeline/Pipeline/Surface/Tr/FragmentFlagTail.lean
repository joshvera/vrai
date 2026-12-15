import Pipeline.Surface.Tr.FragmentBoolGuards

/-! # Experimental F0019 / #248, Boolean bindings after integer prefixes -/

namespace Pipeline.Surface.Tr.Fragment.FlagTail
open _root_.Surface Mixed LocalTail Sequential

/-- Only names bound in the Boolean suffix are available to a use.
The first Boolean initializer instead sees the preceding integer scope. -/
inductive Use (xs : List String) : SExpr → Writes → Nat → Prop where
  | path (r : LocalRef) (hit : r.use.text ∈ xs) : Use xs r.name ⟨[(r.ref,.flag)],r.names⟩ 1
  | neg {e w n} (sp : Span) (sub : Use xs e w n) :
      Use xs (.mk (.unary .not e) sp) (w.mark sp .flag) (n+1)

/-- Copies and negations may rebind any name, including the one read.
The depth estimate is derived separately from the length charge. -/
inductive Suffix (limit : Nat → Prop) : List String → List SStmt → SExpr → Writes → Prop where
  | done {xs e w n} (tail : Use xs e w n) (bound : limit n) : Suffix limit xs [] e w
  | step (b : Sequential.Binding) {xs ss e u v n} (init : Use xs b.value u n) (bound : limit n)
      (rest : Suffix limit (b.binder.text :: xs) ss e v) :
      Suffix limit xs (b.stmt :: ss) e (u.thenWrite v)

inductive Tree : List String → List SStmt → SExpr → Writes → Prop where
  | previous {ns ss e w} (old : BoolTail.Tree ns ss e w) : Tree ns ss e w
  | step (b : Sequential.Binding) {ns ss e u v f n}
      (anchor : Scope.Anchor ns b.value) (init : Scope.Number Scope.syntaxRule b.value u f n)
      (rest : Tree (b.binder.text :: ns) ss e v) : Tree ns (b.stmt :: ss) e (u.thenWrite v)
  | start (b : Sequential.Binding) {ns ss e u v f n}
      (init : BoolTail.Formula ns Scope.syntaxRule b.value u f n)
      (rest : Suffix (fun _ => True) [b.binder.text] ss e v) :
      Tree ns (b.stmt :: ss) e (u.thenWrite v)

inductive Checked (s : Schema) (h : Header) : List String → List SStmt → SExpr → Writes → Prop where
  | previous {ns ss e w} (old : BoolTail.Checked s h ns ss e w) : Checked s h ns ss e w
  | step (b : Sequential.Binding) {ns ss e u v f n}
      (init : Scope.Number (Scope.resolved s h ns) b.value u f n) (small : n ≤ 16)
      (rest : Checked s h (b.binder.text :: ns) ss e v) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v)
  | start (b : Sequential.Binding) {ns ss e u v f n}
      (init : BoolTail.Formula ns (Scope.resolved s h ns) b.value u f n) (small : n ≤ 16)
      (rest : Suffix (· ≤ 16) [b.binder.text] ss e v) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v)

variable {s : Schema} {h : Header} {ns xs : List String} {ss : List SStmt} {e : SExpr}
  {w : Writes} {n : Nat} {p : Span}

theorem Use.depth (tree : Use xs e w n) {d action want t env self}
    (run : expr s self d env action want e = some t) : n ≤ d := by
  induction tree generalizing d action want t with
  | path => cases d <;> first | contradiction | omega
  | neg _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,_⟩ := run
      exact Nat.succ_le_succ (ih sub)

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

theorem Use.ranges (tree : Use xs e w n) (loc : Syntax.Located p e) : Fits e.sp w := by
  induction tree with
  | path => exact ⟨⟨List.forall_mem_singleton.mpr loc.tight.span,List.pairwise_singleton _ _⟩,
      List.forall_mem_singleton.mpr loc.tight.pathSpan,List.pairwise_singleton _ _⟩
  | @neg e _ _ sp _ ih =>
    cases e
    have a := ih loc.unary
    have b := loc.tight.unary.span
    exact ⟨enclose a.1 b (.inl loc.unary_start),(widen a b).2⟩

theorem Suffix.ranges {level limit} (tree : Suffix limit xs ss e w)
    (loc : Syntax.SuffixAt level p ss e) : Fits p w := by
  induction tree generalizing p with
  | done tail => exact widen (tail.ranges loc.nil) (within loc.nil)
  | step b init _ _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (init.ranges l).concat (ih r) (within l) sub sep

theorem Tree.ranges {level} (tree : Tree ns ss e w) (loc : Syntax.SuffixAt level p ss e) : Fits p w := by
  induction tree generalizing p with
  | previous old => exact old.ranges loc
  | step b _ init _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (init.ranges l).1.concat (ih r) (within l) sub sep
  | start b init more =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (init.ranges l).1.concat (more.ranges r) (within l) sub sep

end Pipeline.Surface.Tr.Fragment.FlagTail
