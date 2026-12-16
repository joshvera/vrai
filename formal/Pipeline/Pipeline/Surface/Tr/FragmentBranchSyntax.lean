import Pipeline.Surface.Tr.FragmentInterleaveSource

/-! # Experimental F0019 / #248, lexical recognition of mixed blocks

Classify the syntax only. An unbound path is a candidate for a constructor,
even when its owner needs an expectation. Independent inference must still
resolve it. Only the terminal kind escapes a nested prefix. -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface

def pathKind (h : Header) (ns : Kinds) (p : _root_.Surface.Path) : Option Kind :=
  match p.segments with
  | [x] => match ns.lookup x.text with
    | some k => some k
    | none => if x.text ∈ formalNames h.2 then none else some .variant
  | _ => some .variant

mutual
def classify (h : Header) (ns : Kinds) : SExpr → Option Kind
  | .mk (.path p) _ => pathKind h ns p
  | .mk (.int _) _ => some .number
  | .mk (.block (.mk ss t _)) _ => do
    let ys ← prefixKinds h ns ss
    classify h ys t
  | _ => none

def prefixKinds (h : Header) (ns : Kinds) : List SStmt → Option Kinds
  | [] => some ns
  | .let_ (.mk (.path ⟨[x],_⟩) _) none u _ :: ss => do
    let k ← classify h ns u
    prefixKinds h ((x.text,k) :: ns) ss
  | _ => none
end

def Classified (h : Header) (k : Kind) : Site := fun ns e => classify h ns e = some k

def recognized (h : Header) : Bool :=
  match h.2.kind, h.2.body with
  | .fn, .mk ss (.mk (.binary .eq l r) _) _ =>
    match prefixKinds h [] ss with
    | none => false
    | some ns => match classify h ns l, classify h ns r with
      | some .variant, some .variant => true
      | _, _ => false
  | _, _ => false

variable {h : Header} {ns ys : Kinds} {e : SExpr} {ss : List SStmt} {k : Kind}

theorem prefix_series {K : Site} (seen : prefixKinds h ns ss = some ys) (tail : K ys e) :
    Series (Classified h .number) (Classified h .variant) K ns ss e := by
  induction ss generalizing ns with
  | nil =>
    rw [prefixKinds] at seen
    cases seen
    exact .done tail
  | cons st ss ih =>
    rw [prefixKinds.eq_def] at seen
    split at seen <;> try contradiction
    rename_i x lhs pat u sp restSt eq
    cases eq
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
    obtain ⟨k,init,rest⟩ := seen
    let b : Sequential.Binding := ⟨x,lhs,pat,u,sp⟩
    cases k with
    | variant => exact .step b init (ih rest)
    | number => exact .number b init (ih rest)

theorem recognized_series (ok : recognized h = true) :
    h.2.kind = .fn ∧ ∃ ss l r sp p, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
      Series (Classified h .number) (Classified h .variant)
        (fun ns _ => Classified h .variant ns l ∧ Classified h .variant ns r)
        [] ss (.mk (.binary .eq l r) sp) := by
  unfold recognized at ok
  split at ok <;> try contradiction
  rename_i ss l r sp p kind body
  split at ok <;> try contradiction
  rename_i ys seen
  split at ok <;> try contradiction
  rename_i left right
  exact ⟨kind,_,_,_,_,_,body,prefix_series seen ⟨left,right⟩⟩

theorem class_cases (form : Classified h k ns e) :
    (match k with | .number => Basic ns e | .variant => TagPath h ns e) ∨
    ∃ ss t p sp ys, e = .mk (.block (.mk ss t p)) sp ∧
      prefixKinds h ns ss = some ys ∧ Classified h k ys t := by
  unfold Classified at form
  rw [classify.eq_def] at form
  split at form <;> try contradiction
  · rename_i p sp eq
    left
    cases k with
    | variant =>
      refine ⟨p,sp,rfl,?_⟩
      intro x one
      simp only [pathKind,one] at form
      split at form
      · cases form
        exact .inl (by assumption)
      · split at form <;> first | contradiction | exact .inr ⟨by assumption,by assumption⟩
    | number =>
      rcases p with ⟨xs,path⟩
      unfold pathKind at form
      split at form <;> try contradiction
      rename_i x one
      change xs = [x] at one
      subst xs
      split at form
      · cases form
        exact .inr ⟨⟨x,path,sp⟩,rfl,by assumption⟩
      · split at form <;> cases form
      · cases form
  · cases form
    exact .inl (.inl ⟨_,_,rfl⟩)
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at form
    obtain ⟨ys,seen,tail⟩ := form
    exact .inr ⟨_,_,_,_,ys,rfl,seen,tail⟩

theorem prefix_binding (b : Sequential.Binding) (value : Classified h k ns b.value) :
    prefixKinds h ns (b.stmt :: ss) = prefixKinds h ((b.binder.text,k)::ns) ss := by
  unfold Classified at value
  rw [Sequential.Binding.stmt,prefixKinds]
  simp only [value,Option.bind_eq_bind,Option.bind_some]

theorem Numeric.classified (form : Numeric ns e) : Classified h .number ns e := by
  induction form using Numeric.rec (motive_2 := fun ns ss t _ =>
      ∃ ys, prefixKinds h ns ss = some ys ∧ Classified h .number ys t) with
  | atom b =>
    rcases b with ⟨_,_,rfl⟩ | ⟨r,rfl,hit⟩
    · unfold Classified; rw [classify]
    · unfold Classified
      rw [LocalRef.name,classify]
      simp [pathKind,hit]
  | block _ ih =>
    obtain ⟨ys,seen,tail⟩ := ih
    unfold Classified at *
    rw [classify]
    simp [seen,tail]
  | done _ ih => exact ⟨_,by rw [prefixKinds],ih⟩
  | step _ bad => contradiction
  | number b _ _ value ih =>
    rw [prefix_binding b value]
    exact ih

theorem Series.classified {V K} (code : Series Numeric V K ns ss e)
    (tag : ∀ {ns u}, V ns u → Classified h .variant ns u) :
    ∃ ys, prefixKinds h ns ss = some ys ∧ K ys e := by
  induction code with
  | done last => exact ⟨_,by rw [prefixKinds],last⟩
  | step b init _ ih =>
    rw [prefix_binding b (tag init)]
    exact ih
  | number b init _ ih =>
    rw [prefix_binding b (Numeric.classified (h := h) init)]
    exact ih

theorem Side.classified {d} (side : Side Numeric h d ns e) : Classified h .variant ns e := by
  induction d generalizing ns e with
  | zero => contradiction
  | succ d ih =>
    rcases side with ⟨p,sp,rfl,allowed⟩ | ⟨ss,t,p,sp,rfl,body⟩
    · unfold Classified
      rw [classify]
      unfold pathKind
      split
      · rename_i x one
        rcases allowed x one with hit | ⟨miss,free⟩
        · rw [hit]
        · simp [miss,free]
      · rfl
    obtain ⟨ys,seen,last⟩ := body.classified (fun t => ih t)
    have tag := ih last
    unfold Classified at tag ⊢
    rw [classify]
    simp [seen,tag]

theorem BlockShape.recognized (form : BlockShape h) : recognized h = true := by
  obtain ⟨kind,ss,l,r,sp,p,body,code⟩ := form
  obtain ⟨ys,seen,left,right⟩ := code.classified (h := h) (fun t => Side.classified (d := 16) t)
  have a := Side.classified (h := h) (d := 15) left
  have b := Side.classified (h := h) (d := 15) right
  unfold Classified at a b
  simp [Branch.recognized,kind,body,seen,a,b]

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
