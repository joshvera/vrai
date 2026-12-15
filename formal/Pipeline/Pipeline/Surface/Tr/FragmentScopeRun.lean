import Pipeline.Surface.Tr.FragmentScopeTree
import Pipeline.Surface.Tr.FragmentTypedVisit

/-! # Experimental F0019 / #248, nested returns with exact postorder writes -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Scoped
open _root_.Surface _root_.Surface.Check Syntax Variant

/-- Only the final expression of a scope can introduce another scope.
The prefixes remain in order, then the roots unwind inside out. -/
def writes : List Mark → List Mark
  | [] => []
  | .root o sp :: ps => writes ps ++ [.root o sp]
  | m :: ps => m :: writes ps

def extent : Nat → SExpr → Nat
  | d+1, .mk (.block (.mk ss e _)) _ => 1 + (ss.length + extent d e)
  | _, _ => 1

variable {s : Schema} {ρ : Env} {e : SExpr} {ps : List Mark} {n d : Nat}
  {o : String} {sel : Bool} {base st : St} {h : Header} {p : Span}

theorem prefix_length {K : End} {ss a} (c : Chain s K ρ ss ps n)
    (last : ∀ {ρ ps n}, K ρ ps n → ps.length = a) : ps.length = ss.length + a := by
  induction c with
  | done endpt => simp [last endpt]
  | step _ _ _ _ ih => simp [ih]; omega

theorem Tree.length (tree : Tree s o sel d e ρ ps n) : ps.length = extent d e := by
  induction d generalizing e ρ ps n with
  | zero => contradiction
  | succ d ih =>
    rcases tree with ⟨_,atom,rfl,_⟩ | ⟨_,_,_,_,_,_,rfl,body,rfl,_⟩
    · cases atom <;> rfl
    rw [List.length_cons,extent,prefix_length body (fun t => ih t),Nat.add_comm]

theorem Tree.probe {k} (tree : Tree s o sel d e ρ ps n)
    (a : Context base s h ρ p st) (lim : d ≤ k) :
    (needsContextAt k e).run st = .ok (Fragment.needsContext d e,st) ∧ untypedLiteral e = false := by
  induction d generalizing e ρ ps n k with
  | zero => contradiction
  | succ d ih =>
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    rcases tree with ⟨_,atom,rfl,_⟩ | ⟨_,_,_,_,_,_,rfl,body,rfl,_⟩
    · exact ⟨atom.probe a d j,by cases atom <;> rfl⟩
    cases body with
    | done tail => exact ⟨(ih tail a (k := j) (by omega)).1,rfl⟩
    | step => exact ⟨rfl,rfl⟩

def unwind (base : St) (h : Header) : Finish := fun ps => replay base h (writes ps)

theorem framed_unwind (base h) : Framed (unwind base h) :=
  ⟨fun ps => (framed base h).scope (writes ps),fun ps => (framed base h).body (writes ps)⟩

theorem flat {K : End} {ss} (body : Chain s K ρ ss ps n) (base h st) :
    applyPrefix base h (unwind base h) ss ps st = unwind base h ps st := by
  induction body generalizing st with
  | done => rfl
  | step b name atom rest ih =>
    generalize b.value = value at atom
    cases atom <;> exact ih _

theorem Tree.run (tree : Tree s o sel d e ρ ps n) {k} (pos : Located p e)
    (a : Context base s h ρ e.sp st) (fuel : 6*n ≤ k) :
    let t := unwind base h ps st
    Entries sel k (eid base o) e st t ∧ Owner base o ∧
      Root h e.sp (.def_ (eid base o)) t ∧ Output base s h e.sp st t ps := by
  induction d generalizing e ρ ps n p st k with
  | zero => contradiction
  | succ d ih =>
    rcases tree with ⟨m,atom,rfl,rfl⟩ | ⟨ss,e,outer,sp,ps,n,rfl,chain,rfl,rfl⟩
    · obtain ⟨both,own,out⟩ := atom.run pos a k
      have read := out.kept (last := put base h st m)
        ⟨rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩ m (.head _)
      cases atom with
      | ctor => exact ⟨both,own,read.2.ty,out⟩
      | use => exact ⟨both,own,fun cx key => (read.2 cx key).2,out⟩
    have endpoint : Terminal base s h o (Tree s o sel d e) e (expect sel (.def_ (eid base o)))
        (.def_ (eid base o)) (unwind base h) := by
      intro env qs i z t b endpt loc ctx lim
      obtain ⟨both,keep⟩ := ih endpt loc ctx lim
      exact ⟨both.1,keep⟩
    obtain ⟨j,rfl⟩ : ∃ j, k = j+4 := ⟨k-4,by omega⟩
    obtain ⟨_,q,sub,lt,loc⟩ := pos.suffix
    obtain ⟨run,own,_,out⟩ := chain.block loc (a.restrict sub) (d := j) (by omega)
      (framed_unwind base h) endpoint outer
    rw [flat chain] at run out
    have here : Inside sp sp := pos.tight.span
    have slot := a.slot here out.frame (out.frame.outside sp (fun bad => Nat.not_le_of_gt lt bad.2.2))
    have both := Variant.record (d := j+9) (e := .mk (.block (.mk ss e outer)) sp)
      (st := st) (selected := sel) (id := eid base o) slot (by simp [Expr.k]) (by
        rw [exprBodyAt] <;> try solve | cases sel <;> simp [expect]
        simp only [Expr.k]
        exact run)
    obtain ⟨basis,read⟩ := Deep.saved out.basis slot (.def_ (eid base o))
    have f := type_frame (unwind base h ps st) here (headerKey h) (.def_ (eid base o))
    simp only [unwind,writes,replay,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨both,own,read,(out.frame.widen sub).trans f,basis,?_⟩
    intro last l m mem
    rcases List.mem_cons.mp mem with rfl | i
    · exact ⟨own,fun cx k => (l.ty sp here cx).trans (read cx k)⟩
    · apply out.kept _ m i
      exact (l.restrict sub).before f.types (fun z inside =>
        SameAt.type_other _ (by rintro rfl; exact Nat.not_le_of_gt lt inside.2.2) _ _)

end Pipeline.Surface.Tr.Fragment.TypedChain.Scoped
