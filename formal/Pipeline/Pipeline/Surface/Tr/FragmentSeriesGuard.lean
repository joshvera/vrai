import Pipeline.Surface.Tr.FragmentSeries

/-! # Experimental F0019 / #248, comparison after the numeric prefix -/

namespace Pipeline.Surface.Tr.Fragment.Series
open _root_.Surface Mixed LocalTail Sequential
open DualTail (Context empty push)
open CompareGuards (view)

def flag (x : LocalRef) : Writes := ⟨[(x.ref,.flag)],x.names⟩
def test (sp : Span) (l r : SExpr) (u v : Info) : Info :=
  ⟨(Wrapped.order 15 l r u.marks v.marks).mark sp .flag,⟨[],[]⟩,max u.height v.height + 1⟩

def both (x : LocalRef) (root : Span) (a : Info) : Info :=
  ⟨((flag x).thenWrite a.marks).mark root .flag,⟨[],[]⟩,max 1 a.height + 1⟩

def finish : Parse := fun ρ e => match e with
  | .mk (.binary .and (.mk (.path ⟨[x],path⟩) ref) (.mk (.binary .lt l r) sp)) root =>
    if x.text ∈ ρ .flag then do
      return both ⟨x,path,ref⟩ root (test sp l r (← number 15 ρ l) (← number 15 ρ r))
    else none
  | _ => none

inductive Result : Tail where
  | conj (x : LocalRef) {ρ : Context} {l r : SExpr} {u v : Info} (root sp : Span)
      (hit : x.use.text ∈ ρ .flag) (left : Operand 15 ρ l u) (right : Operand 15 ρ r v) :
      Result ρ (.mk (.binary .and x.name (.mk (.binary .lt l r) sp)) root)
        (both x root (test sp l r u v))

def literal (sp : Span) : Info := atom ⟨[(sp,.flag)],[]⟩

def guardInfo (sp root : Span) (a : Info) : Info :=
  let body := cons (literal sp) a
  ⟨body.marks.mark root .flag,⟨[],[]⟩,body.height+1⟩

/-- The outer prefix and every nested operand use the same syntax walk.
A Boolean name hidden by an integer is unavailable to the final test. -/
def inspect : SExpr → Option Info
  | .mk (.block (.mk (.let_ (.mk (.path ⟨[x],_⟩) _) none (.mk (.bool _) sp) _ :: ss) e _)) root =>
    (walk (number 16) finish (push empty x.text .flag) ss e).map (guardInfo sp root)
  | _ => none

inductive Guard : SExpr → Info → Prop where
  | block (x : Ident) (path pat : Span) (v : Bool) (sp stmt body root : Span)
      {ss : List SStmt} {e : SExpr} {a : Info}
      (tree : Spine 16 Result (push empty x.text .flag) ss e a) :
      Guard (.mk (.block (.mk ((Sequential.Binding.mk x path pat (.mk (.bool v) sp) stmt).stmt :: ss)
        e body)) root) (guardInfo sp root a)

variable {s : Schema} {h : Header} {ρ : Context} {ss : List SStmt} {e : SExpr} {a : Info}
  {p : Span}

theorem finish_sound (run : finish ρ e = some a) : Result ρ e a := by
  unfold finish at run
  split at run <;> try contradiction
  rename_i x path ref l r sp root
  split at run <;> try contradiction
  rename_i hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,left,_,right,rfl⟩ := run
  exact .conj ⟨x,path,ref⟩ root sp hit (number_sound left) (number_sound right)

theorem inspect_sound (run : inspect e = some a) : Guard e a := by
  rw [inspect.eq_def] at run
  split at run <;> try contradiction
  rename_i x path pat v sp stmt ss tail body root
  obtain ⟨_,t,rfl⟩ := Option.map_eq_some_iff.mp run
  exact .block x path pat v sp stmt body root (walk_sound number_sound finish_sound t)

theorem Result.size (ok : Result ρ e a) : FitsSize e a := by
  cases ok with | conj x root sp hit left right =>
  intro s m depth env want t run
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨_,_,_,_,_,more,_,size,_⟩ := Operands.sizes_of run
    cases depth with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,l,r,_,eq,_⟩ := Operands.sizes_of more
      have i := left.size l
      have j := right.size r
      simp [both,test,size,eq,node]; omega

theorem Guard.size (ok : Guard e a) : FitsSize e a := by
  cases ok with | block x path pat v sp stmt body root tree =>
  intro s m depth env want t run
  obtain ⟨_,_,_,scan,_,size⟩ := Nested.inner_input_at run
  obtain ⟨_,val,more⟩ := scanAt_step ⟨x,path,pat,.mk (.bool v) sp,stmt⟩ scan
  have bound := tree.size Result.size more
  simp [node,leaf] at bound
  simp [guardInfo,cons,literal,atom]; omega

include s h

theorem Result.range (ok : Result ρ e a) (loc : Syntax.Located p e) : Fits e.sp a.marks := by
  cases ok with | conj x root sp hit left right =>
  obtain ⟨l,r⟩ := operands loc
  have lhs := ((Fusion.Formula.path x hit).ranges l).2
  have rhs := (Grouped.Test.compare (s := s) (h := h) sp (.inl rfl) left.trace right.trace).ranges r
  exact (pair_fit loc lhs rhs .flag).2

theorem Spine.range (ok : Spine 16 Result ρ ss e a)
    {level} (loc : Syntax.SuffixAt level p ss e) : Fits p a.marks := by
  induction ok generalizing p with
  | done tail => exact widen (tail.range (s := s) (h := h) loc.nil) (within loc.nil)
  | step b op _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact ((op.trace (s := s) (h := h)).ranges l).1.concat (ih r) (within l) sub sep

theorem Guard.range (ok : Guard e a) (loc : Syntax.Located p e) : Fits e.sp a.marks := by
  cases ok with | block x path pat v sp stmt body root tree =>
  obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
  obtain ⟨l,_,i,sep,r⟩ := binding_at (b := ⟨x,path,pat,.mk (.bool v) sp,stmt⟩) inside
  have lhs := (Fusion.Value.flag (ρ := empty) (.lit v sp)).ranges l
  have fit := lhs.concat (tree.range (s := s) (h := h) r) (within l) i sep
  exact ⟨Mixed.enclose fit.1 sub (.inr lt),(widen fit sub).2⟩

end Pipeline.Surface.Tr.Fragment.Series
