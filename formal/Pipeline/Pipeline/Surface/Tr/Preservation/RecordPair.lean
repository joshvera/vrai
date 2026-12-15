import Pipeline.Surface.Tr.Preservation.RecordCorrespondence

/-! Experimental #249. Two fields, reversed writes and a local shorthand.
These controls supply the span table. They do not assume or establish that
the front end has constructed it. The same receiver feeds the spread. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.IntLayout.Example
open _root_.Surface TypedTLA

def x : Ident := ⟨"x",10,11⟩
def y : Ident := ⟨"y",5,6⟩
def owner : _root_.Surface.Path := ⟨[⟨"S",0,1⟩],0,1⟩
def site : Span := ⟨0,40⟩
def selfSite : Span := ⟨31,35⟩
def out : Span := ⟨0,42⟩
def old : Assignment := fun f => if f = "x" then 7 else if f = "y" then 8 else 6
def new : Assignment := fun _ => 9
def initial : Entries := [(y,none),(x,some (.mk (.int 7) ⟨13,14⟩))]
def writes : Entries := [(x,some (.mk (.int 9) ⟨13,14⟩))]
def make (gs : Entries) : SExpr := .mk (.struct owner [] gs none) site
def edit : SExpr := .mk (.struct owner [] writes (some (.mk .selfValue selfSite))) site

def context (ks : Keys) : Cx :=
  { unit := 0, fn := "step", self := some "self", locals := [("y","step.y")]
    st := { units := #[], model := default, types := #[⟨"S",.struct (fields ks)⟩]
            tyAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty)
              |>.insert (0,0,40) (.def_ 0) |>.insert (0,31,35) (.def_ 0)
              |>.insert (0,13,14) .int } }

def env (ks : Keys) : TyEnv := (Pipeline.Model.selfTy (shape ks)).extend "step.y" .int
def locals (ks : Keys) : Locals := [("y",.scalar (.int 8)),("self",.state (rowOf ks old))]
def store (ks : Keys) : ValEnv := (Pipeline.Model.env (tuple ks old)).extend "step.y" (.int 8)
def spec (ks : Keys) : Schema := ⟨"S",[],schema ks⟩

abbrev Result (ks : Keys) := Corresponds ks (spec ks) 1 5 (locals ks) (context ks) (env ks) (store ks)
abbrev Read (ks : Keys) (e : SExpr) (f : Ident) :=
  Projects (spec ks) 1 7 (locals ks) (context ks) (env ks) (store ks) e f out

variable {ks : Keys}

theorem plain {ks : Keys} {sp : Span} :
    (context ks).wantAtRec (context ks).unit sp = none := by
  simp [Cx.wantAtRec,context]

theorem integer {ks : Keys} : bvAt (context ks) ⟨13,14⟩ = none := by
  simp [bvAt,Cx.tyAtRec,context]
  rfl

theorem declared {ks : Keys} : (context ks).tyAtRec (context ks).unit site = some (.def_ 0) := by
  simp only [Cx.tyAtRec,context,site,Std.HashMap.get?_insert]
  simp

theorem receiver_input (ks : Keys) :
    Receiver ks (context ks) (env ks) (locals ks) (store ks) old selfSite "self" :=
  ⟨rfl,rfl,rfl,rfl,plain⟩

theorem entries (ks : Keys) : ∀ p ∈ initial,
    Supplied (spec ks) 1 3 (locals ks) (context ks) (env ks) (store ks) old p := by
  intro p hp
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact .shorthand y "step.y" rfl rfl rfl rfl
  · exact literal rfl rfl plain integer

theorem patch (ks : Keys) (mem : "x" ∈ ks) :
    Written ks (spec ks) 1 3 (locals ks) (context ks) (env ks) (store ks) new writes := by
  refine ⟨rfl,by decide,?_,?_⟩
  · simpa [names,writes,x] using mem
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact literal rfl rfl plain integer

def pair := ["x","y"]

theorem pair_layout : Layout pair (context pair) 0 :=
  ⟨by decide,⟨"S",rfl⟩,rfl,by decide⟩

theorem pair_construct : Result pair (make initial) old := by
  have h : Written pair (spec pair) 1 3 (locals pair) (context pair) (env pair) (store pair) old initial :=
    ⟨rfl,by decide,by simp [names,initial,x,y,pair],entries pair⟩
  exact construct pair_layout h (by simp [names,initial,x,y,pair]) declared plain owner

theorem pair_project : Read pair (make initial) x 7 ∧ Read pair (make initial) y 8 :=
  ⟨project pair_layout pair_construct (by decide) declared plain,
   project pair_layout pair_construct (by decide) declared plain⟩

theorem pair_self :
    Read pair (.mk .selfValue selfSite) y 8 ∧
    value (spec pair) true 3 (locals pair) (some .int)
      (.mk (.field (.mk .selfValue selfSite) y) out) = some (.scalar (.int 8)) := by
  have base : (context pair).tyAtRec 0 selfSite = some (.def_ 0) := by
    simp only [Cx.tyAtRec,context,selfSite,Std.HashMap.get?_insert]
    simp
  have observed : Read pair (.mk .selfValue selfSite) y 8 :=
    project pair_layout (receiver (receiver_input pair) _ 1 4) (by decide) base plain
  exact ⟨observed,ordinary_projection observed rfl⟩

theorem pair_update :
    Result pair edit (override writes new old) ∧ Read pair edit x 9 ∧ Read pair edit y 8 := by
  have h := patch pair (by decide)
  have r := receiver_input pair
  have upd := update pair_layout h r (sp := site) declared plain owner
  exact ⟨upd,project pair_layout upd (by decide) declared plain,
    unchanged pair_layout h r declared plain owner (by decide) (by decide) plain⟩

theorem pair_swapped :
    ¬ ∃ t : Tm .empty (env pair) (shape pair), tr 5 .empty (env pair) (context pair) edit = .ok ⟨_,t⟩ ∧
      evalM elabCfg .empty (store pair) t.e = .ok (.pair (.int 8) (.int 9)) := by
  apply rejects pair_update.1
  change Val.pair (.int 9) (.int 8) ≠ _
  intro h
  cases h

end Pipeline.Surface.Tr.Fragment.Preservation.IntLayout.Example
