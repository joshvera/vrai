import Pipeline.Surface.Tr.FragmentInterleaveCheck

/-! # Experimental F0019 / #248, replay whole initializer segments before binding -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface _root_.Surface.Check Syntax Variant
open Sequential (visitAt binding_at)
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

theorem replay_append (base h us ws st) :
    replay base h (us ++ ws) st = replay base h ws (replay base h us st) := List.foldl_append

/-- Induct once for both a variant return and a predicate comparison.
Only the suffix sees the binder. Each initializer restores the incoming
scope, and all its writes survive in the disjoint suffix. -/
theorem Line.visit (chain : Line copies I K ρ ss ps ws n) (loc : SuffixAt k p ss e)
    (a : Context base s h ρ p (inScope sc st))
    (ints : Integers copies ρ (inScope sc st).body) (fuel : 6*n ≤ d)
    (initial : Checks copies base s h I) (laws : Framed (fun _ => finish))
    (tail : Returns copies base s h o K e want result finish) :
    let t := finish (replay base h ws st)
    ∃ out, (visitAt (d+7) want ss e).run (inScope sc st) = .ok ({ty := result},inScope out t) ∧
      (ss = [] → (exprAt (d+7) e want).run (inScope sc st) = .ok ({ty := result},inScope out t)) ∧
      Owner base o ∧ Root h e.sp result t ∧ Output base s h p st t ps := by
  induction chain generalizing p sc st with
  | @done ρ n ps ws endpoint =>
    have sub := Mixed.within loc.nil
    obtain ⟨run,own,root,ok⟩ := tail endpoint loc.nil (a.restrict sub) ints fuel
    rw [replay_scope,laws.scope []] at run root ok
    refine ⟨sc,?_,fun _ => run,own,root,(ok.strip ((laws.body [] _).trans
      ((framed base h).body ws st))).widen sub⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ρ n w xs us ps ws ss i name init rest ih =>
    obtain ⟨first,q,sub,sep,later⟩ := binding_at (b := b) loc
    have x := Mixed.within first
    have apart : Variant.Apart b.value.sp q := by intro _ i j; unfold Inside at *; omega
    obtain ⟨_,_,_,ty,entry,ok⟩ := init.run first (a.restrict x) ints (d := d) (by omega) initial
    rw [replay_scope] at entry ok
    obtain ⟨next,more⟩ := after_bind (a.restrict sub) ints ok (fun _ i j => apart _ j i) ty b.binder.text
    obtain ⟨out,run,_,owner,root,done⟩ := ih later next more (by omega)
    have written := ok.strip ((framed base h).body us st)
    rw [replay_append]
    exact ⟨out,visit_literal_cons b entry run,by simp,owner,root,written.join done x sub apart⟩

theorem Line.block (chain : Line copies I K ρ ss ps ws n) (loc : SuffixAt k p ss e)
    (a : Context base s h ρ p st)
    (ints : Integers copies ρ st.body) (fuel : 6*n ≤ d)
    (initial : Checks copies base s h I) (laws : Framed (fun _ => finish))
    (tail : Returns copies base s h o K e want result finish) (outer : Span) :
    let t := finish (replay base h ws st)
    (blockAt (d+8) (.mk ss e outer) want).run st = .ok ({ty := result},t) ∧
      Owner base o ∧ Root h e.sp result t ∧ Output base s h p st t ps := by
  obtain ⟨out,run,empty,keep⟩ := chain.visit loc a.scope (fun yes x hit => ints yes x hit) fuel initial laws tail
  refine ⟨?_,keep⟩
  cases ss with
  | cons => exact Nested.pop run
  | nil =>
    have last := empty rfl
    have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {z : St} :
        (tryCatch act k).run z = tryCatch (act.run z) (fun diag => (k diag).run z) := rfl
    unfold inScope at last
    rw [blockAt]
    simp only [scope,Check.enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run,
      List.forIn_nil,StateT.run_pure]
    rw [last]
    rfl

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
