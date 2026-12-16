import Pipeline.Surface.Tr.FragmentDirectWitness

/-! # Experimental F0019 / #248, a varying number of mixed integer bindings -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Links
open _root_.Surface Inventory LocalTail
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

/-- Each step chooses its own binder and reads. No constraint on list
length, freshness, or the validity of a read is built into this data. -/
inductive Link where
  | diff (binder left right : String)
  | add (binder left : String) (value : Int)

def Link.width : Link → Nat
  | .diff .. => 20
  | .add .. => 10

def count (p : Nat) := Numbers.count p ⟨p,p+3⟩ (p+4) ⟨p,p+9⟩

def binding (p len : Nat) (x : String) (value : SExpr) : Sequential.Binding :=
  ⟨ident x (p+4),⟨p+4,p+5⟩,⟨p+4,p+5⟩,value,⟨p,p+len⟩⟩

def Link.atPos (p : Nat) : Link → Sequential.Binding
  | .diff x y z => binding p 20 x
      (.mk (.binary .sub
        (.mk (.binary .sub (useAt y (p+6)).name (count (p+8))) ⟨p+6,p+17⟩)
        (useAt z (p+18)).name) ⟨p+6,p+19⟩)
  | .add x y i => binding p 10 x
      (.mk (.binary .add (useAt y (p+6)).name (.mk (.int i) ⟨p+8,p+9⟩)) ⟨p+6,p+9⟩)

def steps (p : Nat) : List Link → List SStmt
  | [] => []
  | a :: as => (a.atPos p).stmt :: steps (p+a.width) as

structure Args where
  x : String
  start : Int
  links : List Link
  left : String
  right : String
  z : String
  initial : Int
  firstUse : String
  secondUse : String

def sample : Args := ⟨"x",1,[.diff "y" "x" "x"],"y","x","z",2,"z","z"⟩

variable (u : Args)

def stop := 305 + (u.links.map Link.width).sum

def less (p : Nat) : SExpr :=
  .mk (.binary .lt
    (.mk (.binary .add
      (.mk (.binary .add (useAt u.left p).name (useAt u.right (p+2)).name) ⟨p,p+3⟩)
      (count (p+4))) ⟨p,p+13⟩)
    (count (p+14))) ⟨p,p+23⟩

def same (p : Nat) : SExpr :=
  .mk (.binary .eq (useAt u.firstUse (p+8)).name
    (.mk (.binary .add (count (p+11)) (useAt u.secondUse (p+21)).name) ⟨p+11,p+22⟩))
    ⟨p+8,p+22⟩

def constraint : Sequential.Form :=
  ⟨binding 297 8 u.x (.mk (.int u.start) ⟨303,304⟩),steps 305 u.links,
    less u (stop u),⟨295,stop u+27⟩⟩

def invariant : Sequential.Form :=
  let p := stop u+57
  ⟨binding p 8 u.z (.mk (.int u.initial) ⟨p+6,p+7⟩),[],same u p,⟨stop u+55,p+32⟩⟩

def allow := { Scopes.allow with body := (constraint u).body, span := ⟨266,stop u+27⟩ }

def safe : _root_.Surface.FnItem :=
  let p := stop u
  ⟨false,.fn,ident "plain" (p+31),none,
    [⟨ident "arg" (p+37),ty "Box" (p+42),⟨p+37,p+45⟩⟩],ty "Bool" (p+50),
    (invariant u).body,⟨p+28,p+89⟩,[]⟩

def impl := { Scopes.impl with items := [allow u,safe u], span := ⟨255,stop u+91⟩ }

def spec : SpecItem :=
  let p := stop u
  ⟨ident "pathfinder" (p+97), [
    .set (ident "next" (p+110)) (ref "__law_advance" (p+117)) ⟨p+110,p+131⟩,
    .set (ident "init" (p+132)) (ref "__law_reset" (p+139)) ⟨p+132,p+151⟩], ⟨p+92,p+153⟩⟩

def file : SourceFile := ⟨"scope.spock", some "scope", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl (impl u), .spec (spec u)]⟩⟩

def graph : Graph := ⟨"scope.spock", ".", ["tiny"], [("tiny", none)], [file u]⟩

/-- The continuation is independent of the number and spelling of the
earlier bindings. Independent validity will still check every lookup. -/
theorem prepend (links : List Link) (p : Nat) (ns : List String) {e}
    (tail : ∀ names, ∃ w, Scope.Tree names [] e w) :
    ∃ w, Scope.Tree ns (steps p links) e w := by
  induction links generalizing ns p with
  | nil => exact tail ns
  | cons a as ih =>
    obtain ⟨_,rest⟩ := ih (p+a.width) ((a.atPos p).binder.text :: ns)
    cases a with
    | diff x y z =>
      exact ⟨_,.step ((Link.diff x y z).atPos p) trivial
        (.more _ (.inr rfl) rfl
          (.pair _ (.inr rfl) rfl (.use (useAt y (p+6)) trivial)
            (.field (Numbers.arg (p+8)) _ _ _ trivial))
          (.use (useAt z (p+18)) trivial)) rest⟩
    | add x y i =>
      exact ⟨_,.step ((Link.add x y i).atPos p) trivial
        (.pair _ (.inl rfl) rfl (.use (useAt y (p+6)) trivial) (.lit i _)) rest⟩

theorem forms : ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithScope h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,allow u),
    (some (impl u).ty,safe u)] : List Header), WithScope h
  simp only [List.forall_mem_cons, List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Sides.forms Sides.sample _ (.head _))
  refine ⟨.inl old.1,.inl (List.forall_mem_cons.mp old.2).1,
    .inr ⟨constraint u,rfl,⟨_,_,_,_,.base (.plain (.lit u.start _))⟩,?_⟩,
    .inr ⟨invariant u,rfl,⟨_,_,_,_,.base (.plain (.lit u.initial _))⟩,?_⟩,fun _ bad => bad.elim⟩
  · let p := stop u
    apply prepend u.links 305
    intro ns
    exact ⟨_,.done (.compare _ (.inl rfl)
      (.more _ (.inl rfl) rfl
        (.pair _ (.inl rfl) rfl (.use (useAt u.left p) trivial) (.use (useAt u.right (p+2)) trivial))
        (.field (Numbers.arg (p+4)) _ _ _ trivial)) (.field (Numbers.arg (p+14)) _ _ _ trivial))⟩
  · let p := stop u+57
    exact ⟨_,.done (.compare _ (.inr ⟨rfl,.inr trivial⟩) (.use (useAt u.firstUse (p+8)) trivial)
      (.pair _ (.inl rfl) rfl (.field (Numbers.arg (p+11)) _ _ _ trivial)
        (.use (useAt u.secondUse (p+21)) trivial)))⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

private def endsFieldOrBlock : SExpr → Bool
  | .mk (.binary _ _ (.mk (.field ..) _)) _
  | .mk (.binary _ _ (.mk (.block ..) _)) _ => true
  | _ => false

private theorem local_test {x e w n} (t : Test x e w n) : endsFieldOrBlock e = false := by
  cases t with
  | compare _ _ _ right => cases right <;> rfl

private theorem seq_test {ns ss e w} (t : Sequential.More ns ss e w) : endsFieldOrBlock e = false := by
  induction t with
  | done _ test => exact local_test test
  | step _ _ _ _ _ ih => exact ih

private theorem nested_test {pred ns ss e w n} (t : Nested.Tree pred ns ss e w n)
    (flag : pred = true) : endsFieldOrBlock e = false := by
  induction t with
  | test _ test => exact local_test test
  | value => contradiction
  | step _ _ _ _ _ ih | inner _ _ _ _ _ ih => exact ih flag

private theorem excludes_suffix {h : Header} {a b : SStmt} {e : SExpr} {r : Span}
    (kind : h.2.kind = .fn) (body : h.2.body = .mk [a,b] e r) (ends : endsFieldOrBlock e = true) :
    ¬ WithDirect h := by
  obtain ⟨owner,fn⟩ := h
  cases fn
  simp only at kind body
  subst_vars
  let check := fun (b : _root_.Surface.Block) => match b with | .mk _ e _ => endsFieldOrBlock e
  rintro (((old | ⟨f,_,_,_,_,_,shape,_,test⟩) | ⟨f,_,_,_,_,_,_,shape,_,test⟩) | ⟨_,_,shape,_⟩)
  rotate_left
  · have bad : true = false := ends.symm.trans <| (congrArg check shape).trans (seq_test test)
    contradiction
  · have bad : true = false := ends.symm.trans <| (congrArg check shape).trans (nested_test test rfl)
    contradiction
  · cases shape
  rcases old with ((prev | ⟨r,_,_,_,_,shape,_⟩) | ⟨r,_,_,_,_,_,_,shape,_⟩)
  rotate_left
  · have bad : (2 : Nat) = 1 := congrArg (fun | .mk ss _ _ => ss.length) shape
    contradiction
  · have bad : (2 : Nat) = 1 := congrArg (fun | .mk ss _ _ => ss.length) shape
    contradiction
  rcases prev with (((old | ⟨r,_,body⟩) | ⟨e,ps,qs,n,outer,shape,tree⟩) | ⟨e,ps,qs,xs,n,outer,shape,tree⟩)
  · obtain ⟨c⟩ := old
    cases c with
    | literal _ act | binding _ act | copy _ _ act => cases act
    | comparison _ shape => obtain ⟨_,eq⟩ := shape.body; cases eq
    | visit v =>
      cases v with
      | receiver act | parameter act => cases act
      | predicate _ shape nest => cases nest <;> cases shape
  · cases body
  · cases shape
  · cases shape

/-- Two statements followed by a comparison ending in a projection
cannot fit a direct body or any of the earlier local-only suffixes. -/
theorem excludes_direct {h : Header} {a b : SStmt} {l base : SExpr} {field : Ident}
    {op : _root_.Surface.BinaryOp} {p q r : Span} (kind : h.2.kind = .fn)
    (body : h.2.body = .mk [a,b] (.mk (.binary op l (.mk (.field base field) p)) q) r) :
    ¬ WithDirect h := by
  exact excludes_suffix kind body rfl

theorem excludes_block {h : Header} {a b : SStmt} {l : SExpr} {block : _root_.Surface.Block}
    {op : _root_.Surface.BinaryOp} {p q r : Span} (kind : h.2.kind = .fn)
    (body : h.2.body = .mk [a,b] (.mk (.binary op l (.mk (.block block) p)) q) r) :
    ¬ WithDirect h := by
  exact excludes_suffix kind body rfl

theorem outside : ¬ WithDirect (some (impl sample).ty,allow sample) := by
  exact excludes_direct rfl rfl

def tail : Writes :=
  ⟨[(⟨325,348⟩,.flag),(⟨339,348⟩,.number),(⟨339,342⟩,.state),
    (⟨325,338⟩,.number),(⟨329,338⟩,.number),(⟨329,332⟩,.state),
    (⟨327,328⟩,.number),(⟨325,326⟩,.number),
    (⟨311,324⟩,.number),(⟨323,324⟩,.number),(⟨313,322⟩,.number),
    (⟨313,316⟩,.state),(⟨311,312⟩,.number)],
   [(⟨339,342⟩,"arg"),(⟨329,332⟩,"arg"),(⟨327,328⟩,"x"),(⟨325,326⟩,"y"),
    (⟨323,324⟩,"x"),(⟨313,316⟩,"arg"),(⟨311,312⟩,"x")]⟩

def other : Writes :=
  ⟨[(⟨390,404⟩,.flag),(⟨393,404⟩,.number),(⟨403,404⟩,.number),
    (⟨393,402⟩,.number),(⟨393,396⟩,.state),(⟨390,391⟩,.number)],
   [(⟨403,404⟩,"z"),(⟨393,396⟩,"arg"),(⟨390,391⟩,"z")]⟩

def first := tail.types ++ [(⟨303,304⟩,.number)]
def second := other.types ++ [(⟨388,389⟩,.number)]
def xs := tail.names
def ys := other.names

theorem comparison : Scope.Tree ["x"] (constraint sample).rest (constraint sample).test tail :=
  .step ((Link.diff "y" "x" "x").atPos 305) trivial
    (.more _ (.inr rfl) rfl
      (.pair _ (.inr rfl) rfl (.use (useAt "x" 311) trivial)
        (.field (Numbers.arg 313) _ _ _ trivial)) (.use (useAt "x" 323) trivial))
    (.done (.compare _ (.inl rfl)
      (.more _ (.inl rfl) rfl
        (.pair _ (.inl rfl) rfl (.use (useAt "y" 325) trivial) (.use (useAt "x" 327) trivial))
        (.field (Numbers.arg 329) _ _ _ trivial)) (.field (Numbers.arg 339) _ _ _ trivial)))

theorem equality : Scope.Tree ["z"] (invariant sample).rest (invariant sample).test other :=
  .done (.compare _ (.inr ⟨rfl,.inr (by trivial)⟩) (.use (useAt "z" 390) trivial)
    (.pair _ (.inl rfl) rfl (.field (Numbers.arg 393) _ _ _ trivial)
      (.use (useAt "z" 403) trivial)))

theorem recordings :
    ∃ last id, Front.run (graph sample) "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some (impl sample).ty,allow sample) last
      let b := NamedLt.bound (some (impl sample).ty,safe sample) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨311,322⟩ = none ∧ a.resAtRec a.unit ⟨309,310⟩ = none ∧
      a.tyAtRec a.unit ⟨325,328⟩ = none ∧ b.resAtRec b.unit ⟨386,387⟩ = none := by
  obtain ⟨src,v⟩ := valid
  have mem : (some (impl sample).ty,allow sample) ∈ (file sample).ast.items.flatMap headers :=
    .tail _ (.tail _ (.head _))
  have mem' : (some (impl sample).ty,safe sample) ∈ (file sample).ast.items.flatMap headers :=
    .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ :=
    scope_reads (constraint sample) v (f := file sample) (.head _) (forms sample) mem rfl
      (.base (.plain (.lit 1 _))) comparison
  obtain ⟨later,j,run,ty,_,⟨saved,omitted⟩,locals,skip⟩ :=
    scope_reads (invariant sample) v (f := file sample) (.head _) (forms sample) mem' rfl
      (.base (.plain (.lit 2 _))) equality
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,gap _ ?_ ?_,
    miss _ ?_ ?_,skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [tail,other]

end Pipeline.Surface.Tr.Fragment.Witness.Links
