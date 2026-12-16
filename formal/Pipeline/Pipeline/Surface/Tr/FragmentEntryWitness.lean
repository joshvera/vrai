import Pipeline.Surface.Tr.FragmentManyWitness

/-! # Experimental F0019 / #248, the same scoped operand at both entry sites -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Entry
open _root_.Surface Inventory LocalTail
open Links (count binding Link)
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

/-- The second x shadows the first only after both x reads and the
projection in its flattened initializer. Neither x escapes the block. -/
def seed (p : Nat) (i : Int) := binding (p+1) 8 "x" (.mk (.int i) ⟨p+7,p+8⟩)
def update (p : Nat) (read : String) := (Link.diff "x" read "x").atPos (p+9)

def operand (p : Nat) (i : Int) (read : String) : SExpr :=
  let sp := Span.mk p (p+31)
  .mk (.block (.mk [(seed p i).stmt,(update p read).stmt] (useAt "x" (p+29)).name sp)) sp

structure Args where
  left : Int
  right : Int
  firstRead : String
  directRead : String
  after : String

def sample : Args := ⟨7,9,"x","x","z"⟩

variable (u : Args)

def first := binding 297 38 "z" (operand 303 u.left u.firstRead)
def next := binding 335 8 "y" (useAt u.after 341).name

def comparison : SExpr :=
  .mk (.binary .lt (useAt "y" 344).name (count 346)) ⟨344,355⟩

def direct : SExpr :=
  .mk (.binary .lt (operand 390 u.right u.directRead) (count 422)) ⟨390,431⟩

def allow := { Scopes.allow with
  body := .mk [(first u).stmt,(next u).stmt] comparison ⟨295,357⟩, span := ⟨266,357⟩ }

def safe : _root_.Surface.FnItem :=
  ⟨false,.fn,ident "plain" 361,none,[⟨ident "arg" 367,ty "Box" 372,⟨367,375⟩⟩],
    ty "Bool" 380,.mk [] (direct u) ⟨386,433⟩,⟨358,433⟩,[]⟩

def impl := { Scopes.impl with items := [allow u,safe u], span := ⟨255,435⟩ }

def spec : SpecItem := ⟨ident "pathfinder" 441, [
  .set (ident "next" 454) (ref "__law_advance" 461) ⟨454,475⟩,
  .set (ident "init" 476) (ref "__law_reset" 483) ⟨476,498⟩], ⟨436,500⟩⟩

def file : SourceFile := ⟨"entry.spock",some "entry",⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100,ty "Int" 107,⟨100,110⟩⟩],[],⟨87,112⟩⟩,
  .fn Mono.reset,.fn Mono.advance,.impl (impl u),.spec spec]⟩⟩

def graph : Graph := ⟨"entry.spock",".",["tiny"],[("tiny",none)],[file u]⟩

theorem value (p : Nat) (i : Int) (read : String) : Many.Value none [] (operand p i read) :=
  .block _ _ (.step (seed p i) trivial (.lit i _)
    (.step (update p read) trivial
      (.arith _ (.inr rfl)
        (.arith _ (.inr rfl) (.use (useAt read (p+15))) (.field (Numbers.arg (p+17)) _ _ _))
        (.use (useAt "x" (p+27))))
      (.last (List.Mem.head _) (.use (useAt "x" (p+29))))))

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

theorem forms :
    ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithEntry h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,allow u),
    (some (impl u).ty,safe u)] : List Header), WithEntry h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Series.forms Series.sample _ (.head _))
  exact ⟨.inl old.1,.inl (List.forall_mem_cons.mp old.2).1,
    .inr ⟨_,_,_,rfl,.step (first u) trivial (value _ _ _)
      (.copyLt (next u) (useAt u.after 341) (useAt "y" 344) _ rfl rfl
        (.field (Numbers.arg 346) _ _ _))⟩,
    .inr ⟨_,_,_,rfl,.compare _ (.inl rfl) (value _ _ _) (.field (Numbers.arg 422) _ _ _)⟩,
    fun _ bad => bad.elim⟩

private def mixed : SExpr → Bool
  | .mk (.binary _ (.mk (.binary _ _ (.mk (.field ..) _)) _) _) _ => true
  | _ => false

private def startsMixed : List SStmt → Bool
  | .let_ _ _ e _ :: _ => mixed e
  | _ => false

private def secondMixed : SExpr → Bool
  | .mk (.block (.mk (_ :: ss) _ _)) _ => startsMixed ss
  | _ => false

private theorem local_only {e w flat n} (t : Operand e w flat n) : mixed e = false := by
  cases t with
  | pair _ _ _ left _ | more _ _ _ left _ =>
    cases left with
    | pair _ _ _ _ right | more _ _ _ _ right => cases right <;> rfl
    | _ => rfl
  | _ => rfl

private theorem old {e ps qs xs i} (tree : BlockMath.Tree e ps qs xs i) :
    secondMixed e = false := by
  cases tree with
  | base t => cases t with
    | plain a => cases a <;> rfl
    | _ => rfl
  | block _ _ _ _ rest =>
    cases rest with
    | step _ _ _ init _ => exact local_only init
    | inner b eq _ _ =>
      change mixed b.value = false
      rw [eq]; rfl
    | value => rfl
  | _ => rfl

theorem outside_first : ¬ WithMany (some (impl u).ty,allow u) := by
  rintro (prev | ⟨f,shape,⟨_,_,_,_,tree⟩,_⟩)
  · exact Links.excludes_direct rfl rfl prev
  have bad : true = false :=
    (congrArg (fun | .mk (.let_ _ _ e _ :: _) _ _ => secondMixed e | _ => false) shape).trans
      (old tree)
  contradiction

theorem outside_direct : ¬ WithMany (some (impl u).ty,safe u) := by
  rintro ((prev | ⟨_,_,shape,_,_,_,_,tree⟩) | ⟨_,shape,_⟩)
  case inr => cases shape
  case inl.inr =>
    cases shape
    cases tree with
    | test _ _ left _ =>
      have bad : true = false := old left
      contradiction
  rcases prev with ((((prior | ⟨_,_,_,_,_,shape,_⟩) | ⟨_,_,_,_,_,_,_,shape,_⟩) |
    ⟨_,_,_,_,_,_,shape,_⟩) | ⟨_,_,_,_,_,_,_,shape,_⟩)
  all_goals try cases shape
  rcases prior with (((base | ⟨r,_,body⟩) | ⟨_,_,_,_,_,shape,tree⟩) |
    ⟨_,_,_,_,_,_,shape,tree⟩)
  · obtain ⟨c⟩ := base
    cases c with
    | literal _ act | binding _ act | copy _ _ act => cases act
    | comparison _ shape => obtain ⟨_,eq⟩ := shape.body; cases eq
    | visit v =>
      cases v with
      | receiver act | parameter act => cases act
      | predicate _ shape nest => cases nest <;> cases shape
  · cases body
  · cases shape; cases tree
  · cases shape
    cases tree with
    | test _ _ left _ => cases left with
      | plain bad => cases bad

/-- The same syntax derivations still cover all three invalid neighbors.
Only the independent judgment can rule out these out-of-scope reads. -/
theorem refused :
    bounded (graph {sample with firstRead := "z"}) "tiny" = none ∧
    bounded (graph {sample with directRead := "q"}) "tiny" = none ∧
    bounded (graph {sample with after := "x"}) "tiny" = none := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def blockWrites (p : Nat) : Writes :=
  ⟨[(⟨p,p+31⟩,.number),(⟨p+29,p+30⟩,.number),(⟨p+15,p+28⟩,.number),
    (⟨p+27,p+28⟩,.number),(⟨p+17,p+26⟩,.number),(⟨p+17,p+20⟩,.state),
    (⟨p+15,p+16⟩,.number),(⟨p+7,p+8⟩,.number)],
   [(⟨p+29,p+30⟩,"x"),(⟨p+27,p+28⟩,"x"),(⟨p+17,p+20⟩,"arg"),(⟨p+15,p+16⟩,"x")]⟩

def constraint : Writes :=
  ⟨[(⟨344,355⟩,.flag),(⟨346,355⟩,.number),(⟨346,349⟩,.state),
    (⟨344,345⟩,.number),(⟨341,342⟩,.number)] ++ (blockWrites 303).types,
   [(⟨346,349⟩,"arg"),(⟨344,345⟩,"y"),(⟨341,342⟩,"z")] ++ (blockWrites 303).names⟩

def invariant : Writes :=
  ⟨[(⟨390,431⟩,.flag),(⟨422,431⟩,.number),(⟨422,425⟩,.state)] ++ (blockWrites 390).types,
   [(⟨422,425⟩,"arg")] ++ (blockWrites 390).names⟩

theorem shared (p : Nat) (i : Int) :
    ∃ n, Many.Layer Inner.syntaxRules none [] (operand p i "x") (blockWrites p) ⟨[],[]⟩ n :=
  ⟨_,.block _ _ (.step (seed p i) trivial (.base (.base (.lit i _)))
    (.step (update p "x") trivial
      (.more _ (.inr rfl) rfl
        (.pair _ (.inr rfl) rfl (.base (.base (.use (useAt "x" (p+15)) trivial)))
          (.base (.base (.field (Numbers.arg (p+17)) _ _ _ trivial))))
        (.base (.base (.use (useAt "x" (p+27)) trivial))))
      (.last (e := (useAt "x" (p+29)).name) (List.Mem.head _) (.base (.base (.use (useAt "x" (p+29)) trivial))))))⟩

theorem initial_tree :
    Many.Tree [] [(first sample).stmt,(next sample).stmt] comparison constraint := by
  obtain ⟨_,block⟩ := shared 303 7
  exact .step (first sample) trivial block
    (.step (next sample) (List.Mem.head _) (.base (.base (.use (useAt "z" 341) trivial)))
      (.done (.compare _ (.inl rfl) (.base (.base (.use (useAt "y" 344) trivial)))
        (.base (.base (.field (Numbers.arg 346) _ _ _ trivial))))))

theorem direct_tree : Many.Tree [] [] (direct sample) invariant := by
  obtain ⟨_,block⟩ := shared 390 9
  exact .done (.compare _ (.inl rfl) block (.base (.base (.field (Numbers.arg 422) _ _ _ trivial))))

theorem recordings :
    ∃ last id, Front.run (graph sample) "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some (impl sample).ty,allow sample) last
      let b := NamedLt.bound (some (impl sample).ty,safe sample) last
      Mixed.Reads id a constraint.types ∧ Mixed.Names a constraint.names ∧
      Mixed.Reads id b invariant.types ∧ Mixed.Names b invariant.names ∧
      a.tyAtRec a.unit ⟨318,329⟩ = none ∧ a.resAtRec a.unit ⟨316,317⟩ = none ∧
      b.tyAtRec b.unit ⟨405,416⟩ = none ∧ b.resAtRec b.unit ⟨403,404⟩ = none := by
  obtain ⟨src,v⟩ := valid
  have mem : (some (impl sample).ty,allow sample) ∈ (file sample).ast.items.flatMap headers :=
    .tail _ (.tail _ (.head _))
  have mem' : (some (impl sample).ty,safe sample) ∈ (file sample).ast.items.flatMap headers :=
    .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ :=
    entry_reads v (f := file sample) (.head _) (forms sample) mem rfl initial_tree
  obtain ⟨later,j,run,ty,_,⟨saved,omitted⟩,locals,skip⟩ :=
    entry_reads v (f := file sample) (.head _) (forms sample) mem' rfl direct_tree
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,gap _ ?_ ?_,
    omitted _ ?_ ?_,skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [constraint,invariant,blockWrites]

end Pipeline.Surface.Tr.Fragment.Witness.Entry
