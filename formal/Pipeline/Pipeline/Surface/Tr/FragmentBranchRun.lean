import Pipeline.Surface.Tr.FragmentInterleaveCheck

/-! # Experimental F0019 / #248, replay whole initializer segments before binding -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface _root_.Surface.Check Syntax Variant
open Sequential (visitAt)
open IntLet (inScope)

def Runs (base : St) (s : Schema) (h : Header) (I : Init) :=
  ∀ {o e ρ ps ws n p st d}, I o e ρ ps ws n → Located p e →
    Context base s h ρ e.sp st → 6*n ≤ d →
    (exprAt (d+7) e none).run st = .ok ({ty := .def_ (eid base o)},replay base h ws st) ∧
    Owner base o ∧ Output base s h e.sp st (replay base h ws st) ps

def Ends (base : St) (s : Schema) (h : Header) (o : String) (K : TraceEnd) (e : SExpr)
    (want : Option Check.Ty) (result : Check.Ty) (finish : St → St) :=
  ∀ {ρ ps ws n p st d}, K ρ ps ws n → Located p e → Context base s h ρ e.sp st → 6*n ≤ d →
    let t := finish (replay base h ws st)
    (exprAt (d+7) e want).run st = .ok ({ty := result},t) ∧
    Owner base o ∧ Root h e.sp result t ∧ Output base s h e.sp st t ps

def Returns (copies : Bool) (base : St) (s : Schema) (h : Header) (o : String) (K : TraceEnd) (e : SExpr)
    (want : Option Check.Ty) (result : Check.Ty) (finish : St → St) :=
  ∀ {ρ ps ws n p st d}, K ρ ps ws n → Located p e → Context base s h ρ e.sp st → Integers copies ρ st.body → 6*n ≤ d →
    let t := finish (replay base h ws st)
    (exprAt (d+7) e want).run st = .ok ({ty := result},t) ∧
    Owner base o ∧ Root h e.sp result t ∧ Output base s h e.sp st t ps

variable {copies : Bool} {base st : St} {p : Span} {s : Schema} {h : Header} {ρ : Env}
  {sc : List (String × Check.Ty × Check.Opaque)} {ps ws : List Mark} {o : String}
  {k n d : Nat} {I : Init} {K : TraceEnd} {ss : List SStmt} {e : SExpr} {sel : Bool}
  {want : Option Check.Ty} {result : Check.Ty} {finish : St → St}

variable {limit : Nat}

theorem Returns.endpoint (tail : Returns copies base s h o K e want result finish) :
    Endpoint copies base s h K e want result finish limit
      (fun l r t => l = none ∧ r = none ∧ Owner base o ∧ Root h e.sp result t) := by
  intro _ _ _ _ _ _ _ v _ loc ctx nums lim
  obtain ⟨run,own,root,out⟩ := tail v loc ctx nums lim
  exact ⟨none,none,run,⟨rfl,rfl,own,root⟩,out⟩

theorem Checks.executes (initial : Checks copies base s h I) :
    Executes copies base s h I limit :=
  fun v _ loc ctx nums lim => v.checked loc ctx nums lim initial

theorem Line.visit (chain : Line copies I K ρ ss ps ws n) (loc : SuffixAt k p ss e)
    (a : Context base s h ρ p (inScope sc st))
    (ints : Integers copies ρ (inScope sc st).body) (fuel : 6*n ≤ d)
    (initial : Checks copies base s h I) (laws : Framed (fun _ => finish))
    (tail : Returns copies base s h o K e want result finish) :
    let t := finish (replay base h ws st)
    ∃ out, (visitAt (d+7) want ss e).run (inScope sc st) = .ok ({ty := result},inScope out t) ∧
      (ss = [] → (exprAt (d+7) e want).run (inScope sc st) = .ok ({ty := result},inScope out t)) ∧
      Owner base o ∧ Root h e.sp result t ∧ Output base s h p st t ps := by
  obtain ⟨out,_,_,run,empty,⟨rfl,rfl,own,root⟩,ok⟩ :=
    chain.visitFlags (P := fun l r t => l = none ∧ r = none ∧ Owner base o ∧ Root h e.sp result t)
      loc a ints fuel initial.executes (Nat.le_refl _) (fun keep => keep) laws tail.endpoint
  exact ⟨out,run,empty,own,root,ok⟩

theorem Line.block (chain : Line copies I K ρ ss ps ws n) (loc : SuffixAt k p ss e)
    (a : Context base s h ρ p st)
    (ints : Integers copies ρ st.body) (fuel : 6*n ≤ d)
    (initial : Checks copies base s h I) (laws : Framed (fun _ => finish))
    (tail : Returns copies base s h o K e want result finish) (outer : Span) :
    let t := finish (replay base h ws st)
    (blockAt (d+8) (.mk ss e outer) want).run st = .ok ({ty := result},t) ∧
      Owner base o ∧ Root h e.sp result t ∧ Output base s h p st t ps := by
  obtain ⟨_,_,run,⟨rfl,rfl,own,root⟩,ok⟩ :=
    chain.blockFlags (P := fun l r t => l = none ∧ r = none ∧ Owner base o ∧ Root h e.sp result t)
      loc a ints fuel initial.executes (Nat.le_refl _) (fun keep => keep) laws tail.endpoint outer
  exact ⟨by simpa only [ite_self] using run,own,root,ok⟩

theorem Tree.probe {k} (tree : Tree copies s d sel o e ρ ps ws n)
    (a : Context base s h ρ p st) (lim : d ≤ k) :
    (needsContextAt k e).run st = .ok (Fragment.needsContext d e,st) ∧ untypedLiteral e = false := by
  induction d generalizing e ρ ps ws n k with
  | zero => contradiction
  | succ d ih =>
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    rcases tree with ⟨_,atom,rfl,_,_⟩ | ⟨_,_,_,_,_,_,_,rfl,body,rfl,_,_⟩
    · exact ⟨atom.probe a d j,by cases atom <;> rfl⟩
    cases body with
    | done tail => exact ⟨(ih tail a (k := j) (by omega)).1,rfl⟩
    | step => exact ⟨rfl,rfl⟩

theorem Tree.run (tree : Tree copies s d sel o e ρ ps ws n) {k} (pos : Located p e)
    (a : Context base s h ρ e.sp st)
    (ints : Integers copies ρ st.body) (fuel : 6*n ≤ k) :
    let t := replay base h ws st
    Entries sel k (eid base o) e st t ∧ Owner base o ∧
      Root h e.sp (.def_ (eid base o)) t ∧ Output base s h e.sp st t ps := by
  induction d generalizing e ρ ps ws n p st k o sel with
  | zero => contradiction
  | succ d ih =>
    rcases tree with ⟨m,atom,rfl,rfl,rfl⟩ | ⟨ss,e,outer,sp,ps,ws,n,rfl,chain,rfl,rfl,rfl⟩
    · obtain ⟨both,own,out⟩ := atom.run pos a k
      have read := out.kept (last := put base h st m)
        ⟨rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩ m (.head _)
      cases atom with
      | ctor => exact ⟨both,own,read.2.ty,out⟩
      | use => exact ⟨both,own,fun cx key => (read.2 cx key).2,out⟩
    have initial : Checks copies base s h (Tree copies s d false) := by
      intro _ _ _ _ _ _ _ _ _ value loc ctx nums lim
      obtain ⟨both,own,_,out⟩ := ih value loc ctx nums lim
      exact ⟨both.1,own,out⟩
    have endpoint : Returns copies base s h o (Tree copies s d sel o e) e (expect sel (.def_ (eid base o)))
        (.def_ (eid base o)) id := by
      intro env qs us i z t b endpt loc ctx nums lim
      obtain ⟨both,keep⟩ := ih endpt loc ctx nums lim
      exact ⟨both.1,keep⟩
    obtain ⟨j,rfl⟩ : ∃ j, k = j+4 := ⟨k-4,by omega⟩
    obtain ⟨_,q,sub,lt,loc⟩ := pos.suffix
    obtain ⟨run,own,_,out⟩ := chain.block loc (a.restrict sub) ints (d := j) (by omega)
      initial ⟨by intros; rfl,by intros; rfl⟩ endpoint outer
    simp only [id_eq] at run out
    have here : Inside sp sp := pos.tight.span
    have slot := a.slot here out.frame (out.frame.outside sp (fun bad => Nat.not_le_of_gt lt bad.2.2))
    have both := Variant.record (d := j+9) (e := .mk (.block (.mk ss e outer)) sp)
      (st := st) (selected := sel) (id := eid base o) slot (by simp [Expr.k]) (by
        rw [exprBodyAt] <;> try solve | cases sel <;> simp [expect]
        simp only [Expr.k]
        exact run)
    obtain ⟨basis,read⟩ := Deep.saved out.basis slot (.def_ (eid base o))
    have f := type_frame (replay base h ws st) here (headerKey h) (.def_ (eid base o))
    simp only [replay,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨both,own,read,(out.frame.widen sub).trans f,basis,?_⟩
    intro last l m mem
    rcases List.mem_cons.mp mem with rfl | i
    · exact ⟨own,fun cx k => (l.ty sp here cx).trans (read cx k)⟩
    · apply out.kept _ m i
      exact (l.restrict sub).before f.types (fun z inside =>
        SameAt.type_other _ (by rintro rfl; exact Nat.not_le_of_gt lt inside.2.2) _ _)

theorem Spine.visit (chain : Spine I K ρ ss ps ws n) (loc : SuffixAt k p ss e)
    (a : Context base s h ρ p (inScope sc st)) (fuel : 6*n ≤ d)
    (initial : Runs base s h I) (laws : Framed (fun _ => finish))
    (tail : Ends base s h o K e want result finish) :
    let t := finish (replay base h ws st)
    ∃ out, (visitAt (d+7) want ss e).run (inScope sc st) = .ok ({ty := result},inScope out t) ∧
      (ss = [] → (exprAt (d+7) e want).run (inScope sc st) = .ok ({ty := result},inScope out t)) ∧
      Owner base o ∧ Root h e.sp result t ∧ Output base s h p st t ps := by
  apply (chain.line (J := I) (L := K) (fun v => v) (fun v => v)).visit loc a
    (fun yes => by contradiction) fuel _ laws
  · exact fun endpt pos ctx _ lim => tail endpt pos ctx lim
  · exact fun init pos ctx _ lim => initial init pos ctx lim

theorem Spine.block (chain : Spine I K ρ ss ps ws n) (loc : SuffixAt k p ss e)
    (a : Context base s h ρ p st) (fuel : 6*n ≤ d)
    (initial : Runs base s h I) (laws : Framed (fun _ => finish))
    (tail : Ends base s h o K e want result finish) (outer : Span) :
    let t := finish (replay base h ws st)
    (blockAt (d+8) (.mk ss e outer) want).run st = .ok ({ty := result},t) ∧
      Owner base o ∧ Root h e.sp result t ∧ Output base s h p st t ps := by
  exact (chain.line (J := I) (L := K) (fun v => v) (fun v => v)).block loc a
    (fun yes => by contradiction) fuel (fun v pos ctx _ lim => initial v pos ctx lim)
    laws (fun v pos ctx _ lim => tail v pos ctx lim) outer

theorem Value.probe {k} (tree : Value s d sel o e ρ ps ws n)
    (a : Context base s h ρ p st) (lim : d ≤ k) :
    (needsContextAt k e).run st = .ok (Fragment.needsContext d e,st) ∧ untypedLiteral e = false := by
  exact tree.tree.probe a lim

theorem Value.run (tree : Value s d sel o e ρ ps ws n) {k} (pos : Located p e)
    (a : Context base s h ρ e.sp st) (fuel : 6*n ≤ k) :
    let t := replay base h ws st
    Entries sel k (eid base o) e st t ∧ Owner base o ∧
      Root h e.sp (.def_ (eid base o)) t ∧ Output base s h e.sp st t ps := by
  exact tree.tree.run pos a (fun yes => by contradiction) fuel

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
