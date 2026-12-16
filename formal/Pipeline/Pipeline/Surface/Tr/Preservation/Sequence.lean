import Pipeline.Surface.Tr.Preservation.Frames

/-!
# Experimental #249, sequential integer bindings

Induct on the actual statement list. The syntax premise orders the
initializer spans between firstLet and useX. It supplies no checker
results, variable lookups, depth or length bounds.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface LocalTail

/-- A bare path on its own could instead be the receiver or an enum
constructor. Arithmetic, including operations on locals named A or B,
already requires integer children. -/
def Unambiguous (e : SExpr) : Prop :=
  ∀ r : LocalRef, e = r.name → r.use.text ≠ "self" ∧ r.use.text ≠ "A" ∧ r.use.text ≠ "B"

def Series : List SStmt → Nat → Writes → Prop
  | [], _, w => w = ⟨returned 168,letNames⟩
  | a :: ss, lo, w =>
    ∃ x p pat stmt e u flat n v,
      a = .let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt ∧ x.text ≠ "self" ∧
      Operand e u flat n ∧ Unambiguous e ∧ Syntax.Located ⟨lo,168⟩ e ∧
      Series ss e.sp.hi v ∧ w = u.thenWrite v

structure Aligned (env : Env) (sc : Scope) : Prop where
  returnX : sc.lookup "x" = some .int
  integers : ∀ z, env.lookup z = some .int → sc.lookup z = some .int
  sorts : ∀ z t, z ≠ "self" → env.lookup z = some t → t = .int

variable {s : Schema} {src : Source} {env : Env} {sc : Scope} {ss : List SStmt}
  {e : SExpr} {w : Writes} {d lo m k : Nat}

theorem Aligned.start : Aligned [("x",.int),("self",.state)] [("x",.int)] := by
  refine ⟨rfl,?_,?_⟩
  · intro z hit
    simp only [List.lookup_cons] at hit ⊢
    split at hit <;> simp_all
    split at hit <;> contradiction
  · intro z t ne hit
    simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] at hit
    split at hit <;> cases hit
    rfl

theorem Aligned.push (a : Aligned env sc) (x : String) :
    Aligned ((x,.int)::env) ((x,.int)::sc) := by
  refine ⟨?_,?_,?_⟩
  · simp [List.lookup_cons,a.returnX]; split <;> rfl
  · intro z hit
    simp only [List.lookup_cons] at hit ⊢
    split <;> rename_i eq <;> simp [eq] at hit ⊢
    exact a.integers z hit
  · intro z t ne hit
    simp only [List.lookup_cons] at hit
    split at hit
    · cases hit; rfl
    · exact a.sorts z t ne hit

theorem series_int_at {flat n t want} (enums : s.enums = [("E",["A","B"])])
    (a : Aligned env sc) (tree : Operand e w flat n) (bare : Unambiguous e)
    (run : expr s true d env false want e = some t) : t.ty = .int := by
  cases tree with
  | pair _ arith | more _ arith => exact (sum_input arith run).1
  | lit | negative =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,_,rfl⟩ := run
      rfl
  | use r =>
    obtain ⟨ne,na,nb⟩ := bare r rfl
    cases d with
    | zero => contradiction
    | succ d =>
      unfold LocalRef.name at run
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,hit,rfl⟩ := run
      simp only [resolveValue] at hit
      split at hit
      · rename_i ty found
        cases hit
        exact a.sorts _ _ ne found
      · cases want with
        | none => simp [constructor,enums,na,nb] at hit
        | some ty => cases ty <;> simp [constructor,enums,na,nb] at hit

theorem series_int {flat n t} (enums : s.enums = [("E",["A","B"])])
    (a : Aligned env sc) (tree : Operand e w flat n) (bare : Unambiguous e)
    (run : expr s true d env false none e = some t) : t.ty = .int :=
  series_int_at enums a tree bare run

/-- Each step keeps earlier size entries in the accumulator. Read their
bounds back from the final block size. The disjoint nonempty initializer
ranges bound the number of bindings. Each uses two translator steps. -/
theorem Series.framed {f : BlockStep} {sizes final}
    (syntaxOK : Series ss lo w) (enums : s.enums = [("E",["A","B"])])
    (step : LetStep s d f) (scope : Aligned env sc)
    (run : forIn ss (env,sizes) f = some final) (depth : ∀ z ∈ final.2, z.depth < d)
    (lower : 143 ≤ lo) (upper : lo ≤ 168) (small : 2 ≤ d ∧ d ≤ 16)
    (check : 72 ≤ m) (fuel : 2*(168-lo) + 48 ≤ k) :
    (∀ z ∈ sizes, z.depth < d) ∧ Fits ⟨lo,181⟩ w ∧
      Suffix m d k sc ss w.types w.names ∧ Recording.Framed m sc ss w.types w.names := by
  induction ss generalizing env sc sizes lo w k with
  | nil =>
    simp only [Series] at syntaxOK
    subst w
    simp only [List.forIn_nil,pure,Option.some.injEq] at run
    subst final
    obtain ⟨a,rfl⟩ : ∃ a, d = a+2 := ⟨d-2,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ b, k = b+8 := ⟨k-8,by omega⟩
    refine ⟨depth,⟨?_,?_⟩,Suffix.finish m a b sc scope.returnX,
      Recording.Framed.finish m scope.returnX⟩
    · constructor <;> simp [returned,Mixed.Distinct,Syntax.Inside,Span.mk.injEq] <;> omega
    · constructor <;> simp [letNames,Syntax.Inside] <;> omega
  | cons stmt ss ih =>
    obtain ⟨x,p,pat,sp,e,u,flat,n,v,rfl,src,tree,bare,loc,tail,rfl⟩ := syntaxOK
    simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨out,first,rest⟩ := run
    obtain ⟨name,t,init,rfl⟩ := step x p pat sp e env sizes out first
    have ty := series_int enums scope tree bare init
    rw [ty] at rest
    have inside := Mixed.within loc
    obtain ⟨l,h,r⟩ := inside
    change lo ≤ e.sp.lo at l
    change e.sp.hi ≤ 168 at r
    obtain ⟨b,rfl⟩ : ∃ b, k = b+3 := ⟨k-3,by omega⟩
    obtain ⟨before,fits,seq,frames⟩ := ih tail (scope.push x.text) rest (by omega) r
      (k := b+1) (by omega)
    have size := before _ (.head _)
    have val := child_depth (x := t.size) (.tail leaf (.head []))
    have height := operand_depth tree init
    have wide : Syntax.Located ⟨89,233⟩ e := by
      obtain ⟨j,q,hit,ok⟩ := loc
      have outer : Syntax.Inside ⟨89,233⟩ ⟨lo,168⟩ := by unfold Syntax.Inside; dsimp; omega
      exact ⟨j,q,hit,outer.trans ok⟩
    have left : Syntax.Inside ⟨lo,181⟩ e.sp := ⟨l,h,by change e.sp.hi ≤ 181; omega⟩
    have right : Syntax.Inside ⟨lo,181⟩ ⟨e.sp.hi,181⟩ := by unfold Syntax.Inside; dsimp; omega
    obtain ⟨types,names⟩ := (tree.ranges loc).1
    obtain ⟨bound,num⟩ := operand_number (d := d) (k := b) tree wide init ty scope.integers
      (by omega) (by omega)
    exact ⟨fun z mem => before z (.tail _ mem),
      ⟨(Mixed.join .number types fits.1 left right (Nat.le_refl _)).2,
        (Mixed.local_join left right (Nat.le_refl _) names fits.2).1⟩,
      Suffix.cons x p pat sp name src tree (by omega) bound num seq,
      Recording.Framed.cons x p pat sp tree (by omega) bound frames⟩

theorem Series.suffix {f : BlockStep} {sizes final}
    (syntaxOK : Series ss lo w) (enums : s.enums = [("E",["A","B"])])
    (step : LetStep s d f) (scope : Aligned env sc)
    (run : forIn ss (env,sizes) f = some final) (depth : ∀ z ∈ final.2, z.depth < d)
    (lower : 143 ≤ lo) (upper : lo ≤ 168) (small : 2 ≤ d ∧ d ≤ 16)
    (check : 72 ≤ m) (fuel : 2*(168-lo) + 48 ≤ k) :
    (∀ z ∈ sizes, z.depth < d) ∧ Fits ⟨lo,181⟩ w ∧ Suffix m d k sc ss w.types w.names := by
  obtain ⟨before,fits,seq,_⟩ :=
    syntaxOK.framed enums step scope run depth lower upper small check fuel
  exact ⟨before,fits,seq⟩

theorem Series.block {outer} (syntaxOK : Series ss 143 w)
    (enums : s.enums = [("E",["A","B"])]) (input : SmallBlock s d (firstLet :: ss) useX outer)
    (small : 2 ≤ d ∧ d ≤ 16) (check : 72 ≤ m) (fuel : 98 ≤ k) :
    Suffix m d k [("x",.int)] ss w.types w.names ∧
    Mixed.Range ⟨89,181⟩ (w.types ++ sumWrites) ∧ Mixed.LocalRange ⟨89,233⟩ w.names := by
  obtain ⟨f,sizes,final,step,run,depth⟩ := loop_input input
  obtain ⟨_,fits,seq⟩ := syntaxOK.suffix enums step Aligned.start run depth
    (by decide) (by decide) small check fuel
  have initial : Mixed.Range ⟨89,143⟩ sumWrites := by
    constructor <;> simp [sumWrites,flatWrites,Mixed.Distinct,List.pairwise_cons,
      Syntax.Inside,Span.mk.injEq]
  have outer : Syntax.Inside ⟨89,233⟩ ⟨143,181⟩ := by unfold Syntax.Inside; decide
  exact ⟨seq,(Mixed.join .number initial fits.1 (by unfold Syntax.Inside; decide)
    (by unfold Syntax.Inside; decide) (by decide)).2,
    fun p mem => outer.trans (fits.2.1 p mem),fits.2.2⟩

theorem series_accepted {req : InputFile} (syntaxOK : Series ss 143 w)
    (v : Valid (graphAt req (firstLet :: ss) useX) req.key src) :
    Resolved (name := req.key) (graphAt req (firstLet :: ss) useX) src (w.types ++ sumWrites) w.names := by
  obtain ⟨enums,input⟩ := step_size v
  obtain ⟨seq,ty,names⟩ := syntaxOK.block (m := 99971) (k := 998) enums input
    (by decide) (by decide) (by decide)
  have outer : Syntax.Inside ⟨89,233⟩ ⟨89,181⟩ := by unfold Syntax.Inside; decide
  exact (seq.trace ⟨fun p h => outer.trans (ty.inside p h),ty.unique⟩ names).resolved v

theorem series_choice_accepted {req : InputFile} (syntaxOK : Series ss 143 w)
    (v : Valid (graphAt req [] (withSiblings (firstLet :: ss))) req.key src) :
    Resolved (name := req.key) (graphAt req [] (withSiblings (firstLet :: ss))) src
      (siblings ++ (w.types ++ sumWrites)) w.names := by
  obtain ⟨enums,input⟩ := step_size v
  obtain ⟨seq,ty,names⟩ := syntaxOK.block (m := 99968) (k := 994) enums (choice_size input)
    (by decide) (by decide) (by decide)
  have right : Mixed.Range ⟨185,225⟩ siblings := by
    constructor <;> simp [siblings,returned,Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  exact (seq.choice (Mixed.join .number ty right (by unfold Syntax.Inside; decide)
    (by unfold Syntax.Inside; decide) (by decide)).2 names).resolved v

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
