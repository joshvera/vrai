import Pipeline.Surface.Tr.Preservation.Actions

/-!
Experimental #248. Decide inhabitation of the existing preservation judgment
at the actual source and translator budgets. The payload is a proof, so the
executable checks only constructor tags, names, recorded reads and budgets.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Builder
open _root_.Surface TypedTLA

/-- Body lives in Prop. Lift it to the element universe of Option. -/
abbrev Checked (P : Prop) := Option (PLift P)

variable {P Q R : Prop}

private def test (P : Prop) [Decidable P] : Checked P :=
  if proof : P then some ⟨proof⟩ else none

private def both (x : Checked P) (y : Checked Q) (f : P → Q → R) : Checked R :=
  match x, y with
  | some a, some b => some ⟨f a.down b.down⟩
  | _, _ => none

private theorem test_ok (p : Prop) [Decidable p] : (test p).isSome = true ↔ p := by
  unfold test
  split <;> simp_all

private theorem both_ok (x : Checked P) (y : Checked Q) (f : P → Q → R) :
    (both x y f).isSome = true ↔ x.isSome = true ∧ y.isSome = true := by
  cases x <;> cases y <;> simp [both]

-- The checker types and resolutions have no structural DecidableEq.
private def slot (i : Nat) : (v : Option Check.Ty) → Checked (v = some (.def_ i))
  | some (.def_ j) => (test (j = i)).map fun h => ⟨by rw [h.down]⟩
  | _ => none

private def localName (x : String) : (v : Option Check.Res) → Checked (v = some (.local_ x))
  | some (.local_ y) => (test (y = x)).map fun h => ⟨by rw [h.down]⟩
  | _ => none

private def flagType : (v : E Check.Ty) → Checked (v = .ok .bool)
  | .ok .bool => some ⟨rfl⟩
  | _ => none

private def intType : (v : E Check.Ty) → Checked (v = .ok .int)
  | .ok .int => some ⟨rfl⟩
  | _ => none

private theorem flag_ok {v : E Check.Ty} (h : v = .ok .bool) :
    (flagType v).isSome = true := by
  subst v
  rfl

private theorem int_ok {v : E Check.Ty} (h : v = .ok .int) :
    (intType v).isSome = true := by
  subst v
  rfl

private theorem slot_ok {v i} (h : v = some (Check.Ty.def_ i)) :
    (slot i v).isSome = true := by
  subst v
  simp [slot,test]

private theorem local_ok {v x} (h : v = some (Check.Res.local_ x)) :
    (localName x v).isSome = true := by
  subst v
  simp [localName,test]

variable (id : Nat) (key : String) (cx : Cx) (Δ : TyEnv)

def number : (d k : Nat) → (e : SExpr) → Checked (∃ t, Number id cx key Δ d k e t)
  | _+1, _+1, .mk (.int n) sp =>
    (test (bvAt cx sp = none)).map fun h => ⟨⟨_,.lit n h.down⟩⟩
  | _+2, _+1, .mk (.unary .neg (.mk (.int n) _)) sp =>
    both (test (i64 n = true)) (test (bvAt cx sp = none))
      fun fits plain => ⟨_,.negative n fits plain⟩
  | _+1, _+2, .mk (.path ⟨[x],p⟩) _ =>
    both (localName x.text (cx.resAtRec cx.unit p))
      (test (cx.locals.lookup x.text = some (cx.name x.text) ∧ Δ (cx.name x.text) = some .int))
      fun hit h => ⟨_,.read x hit h.1 h.2⟩
  | _+2, _+3, .mk (.field (.mk .selfValue p) x) _ =>
    both (test (x.text = key ∧ Δ "self" = some .int)) (slot id (cx.tyAtRec cx.unit p))
      fun h hit => ⟨_,.field x h.1 h.2 hit⟩
  | d+1, k+3, .mk (.binary .add l r) sp =>
    both (both (number d k l) (number d k r) And.intro)
      (test (bvAt cx l.sp = none ∧ bvAt cx r.sp = none)) fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.op sp true a b h.1 h.2⟩
  | d+1, k+3, .mk (.binary .sub l r) sp =>
    both (both (number d k l) (number d k r) And.intro)
      (test (bvAt cx l.sp = none ∧ bvAt cx r.sp = none)) fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.op sp false a b h.1 h.2⟩
  | d+1, k+2, .mk (.block (.mk [] e inner)) sp =>
    (number d k e).map fun h => ⟨h.down.elim fun _ n => ⟨_,.group sp inner n⟩⟩
  | _, _, _ => none

private theorem fallback (x y : Checked P) :
    (x <|> y).isSome = true ↔ x.isSome = true ∨ y.isSome = true := by
  cases x <;> simp

-- Only the initializer's actual sort can open the continuation. Eagerly
-- trying both extended contexts would duplicate work at each declaration.
private def followedBy (x : Checked P) (y : Unit → Checked Q) : Checked (P ∧ Q) :=
  x.bind fun h => (y ()).map fun g => ⟨h.down,g.down⟩

private theorem followedBy_ok (x : Checked P) (y : Unit → Checked Q) :
    (followedBy x y).isSome = true ↔ x.isSome = true ∧ (y ()).isSome = true := by
  cases x <;> simp [followedBy]

def conditionAt (id : Nat) (key : String) (cx : Cx) (Δ : TyEnv) (flags : List String) :
    (d k : Nat) → (e : SExpr) → Checked (∃ t, GuardAt id key cx Δ flags d k e t)
  | _+1, _+1, .mk (.bool b) sp => some ⟨⟨_,.lit sp b⟩⟩
  | d+1, k+3, .mk (.binary .lt l r) sp =>
    both (both (number id key cx Δ d k l) (number id key cx Δ d k r) And.intro)
      (test (bvAt cx l.sp = none ∧ bvAt cx r.sp = none)) fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.lt sp a b h.1 h.2⟩
  | d+1, k+3, .mk (.binary .and l r) sp =>
    both (both (conditionAt id key cx Δ flags d k l) (conditionAt id key cx Δ flags d k r) And.intro)
      (test (bvAt cx l.sp = none ∧ bvAt cx r.sp = none)) fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.conj sp a b h.1 h.2⟩
  | d+1, k+2, .mk (.block (.mk [] e inner)) sp =>
    (conditionAt id key cx Δ flags d k e).map fun h => ⟨h.down.elim fun _ g => ⟨_,.group sp inner g⟩⟩
  | d+1, k+2, .mk (.unary .not e) sp =>
    (conditionAt id key cx Δ flags d k e).map fun h => ⟨h.down.elim fun _ g => ⟨_,.neg sp g⟩⟩
  | d+1, k+3, .mk (.binary .eq l r) sp =>
    let plain := test (bvAt cx l.sp = none ∧ bvAt cx r.sp = none)
    (both (both (conditionAt id key cx Δ flags d (k+1) l) (conditionAt id key cx Δ flags d k r) And.intro) plain fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.equal sp a b h.1 h.2⟩) <|>
    (both (both (number id key cx Δ d (k+1) l) (number id key cx Δ d k r) And.intro) plain
      fun args h => by
        obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := args
        exact ⟨_,.intEq sp a b h.1 h.2⟩)
  | _+1, _+2, .mk (.path ⟨[x],p⟩) _ =>
    both (localName x.text (cx.resAtRec cx.unit p))
      (test (x.text ∈ flags ∧ cx.locals.lookup x.text = some (cx.name x.text) ∧
        Δ (cx.name x.text) = some .bool)) fun hit h => ⟨_,.read x h.1 hit h.2.1 h.2.2⟩
  | d+1, k+3, .mk (.block (.mk
          (.let_ (.mk (.path ⟨[x],p⟩) _) ann v _ :: ss) e inner)) outer =>
    (both (both (test (one ⟨[x],p⟩ = some x.text ∧ x.text ≠ "self" ∧
        ann.all (fun a => typeName a == some "Bool") = true))
        (flagType (noteAt .bool cx v.sp ann)) And.intro)
      (followedBy (conditionAt id key cx Δ flags d k v) fun _ =>
        conditionAt id key (cx.bind x.text) (Δ.extend (cx.name x.text) .bool)
          (x.text :: flags) (d+1) (k+2) (.mk (.block (.mk ss e inner)) outer))
      fun h args => by
        obtain ⟨⟨_,init⟩,⟨_,rest⟩⟩ := args
        exact ⟨_,.bindFlag h.1.1 h.1.2.1 h.1.2.2 h.2 init rest⟩) <|>
    (both (both (test (one ⟨[x],p⟩ = some x.text ∧ x.text ≠ "self" ∧
        ann.all (fun a => typeName a == some "Int") = true))
        (intType (noteAt .int cx v.sp ann)) And.intro)
      (followedBy (number id key cx Δ d k v) fun _ =>
        conditionAt id key (cx.bind x.text) (Δ.extend (cx.name x.text) .int)
          (x.text :: flags) (d+1) (k+2) (.mk (.block (.mk ss e inner)) outer))
      fun h args => by
        obtain ⟨⟨_,init⟩,⟨_,rest⟩⟩ := args
        exact ⟨_,.bindInt h.1.1 h.1.2.1 h.1.2.2 h.2 init rest⟩)
  | _, _, _ => none

private def each {p : SExpr → Prop} (f : ∀ e, Checked (p e)) :
    (es : List SExpr) → Checked (∀ e ∈ es, p e)
  | [] => some ⟨by simp⟩
  | e :: es => both (f e) (each f es) fun head tail => List.forall_mem_cons.mpr ⟨head,tail⟩

/-- Alternatives share the same budget and environment. The recursive
call on a let continuation extends both environments after the initializer. -/
def build (i : Nat) (label : String) (c : Cx) (env : TyEnv) :
    (d k : Nat) → (ss : List SStmt) → (e : SExpr) → Checked (Body i label c env d k ss e)
  | d+1, k+6, [], .mk (.struct p [] [(x,some e)] none) sp =>
    both (both (test (x.text = label)) (slot i (c.tyAtRec c.unit sp)) And.intro)
      (number i label c env d k e) fun h n => n.elim fun _ num => .ret p x h.1 h.2 num
  | d, k+2, .require cond sp :: ss, e =>
    both (conditionAt i label c env [] d k cond) (build i label c env d (k+1) ss e)
      fun h rest => h.elim fun _ g' => .require sp g' rest
  | d, k+3, .let_ (.mk (.path ⟨[x],p⟩) pat) none v sp :: ss, e =>
    both (both (test (one ⟨[x],p⟩ = some x.text ∧ x.text ≠ "self" ∧ c.name x.text ≠ "self"))
        (number i label c env d k v) And.intro)
      (build i label (c.bind x.text) (env.extend (c.name x.text) .int) d (k+1) ss e)
      fun h rest => h.2.elim fun _ num => .bind x p pat sp h.1.1 h.1.2.1 h.1.2.2 num rest
  | d+1, k+2, [], .mk (.block (.mk ss tail sp)) outer =>
    (build i label c env d k ss tail).map fun h => ⟨.block sp outer h.down⟩
  | d+1, k+3, [], .mk (.any [] (.arms es)) sp =>
    (each (p := Body i label c env d (k+1) []) (build i label c env d (k+1) []) es).map
      fun h => ⟨.any sp es h.down⟩
  | _, _, _, _ => none

variable {id key cx Δ} {d k : Nat} {ss : List SStmt} {e : SExpr}

private theorem number_ok {t} (ok : Number id cx key Δ d k e t) :
    (number id key cx Δ d k e).isSome = true := by
  induction ok with
  | lit n plain => rw [number]; simp [test,plain]
  | group _ _ _ ih => rw [number,Option.isSome_map]; exact ih
  | negative n fits plain => rw [number,both_ok,test_ok,test_ok]; exact ⟨fits,plain⟩
  | read x hit bound typed =>
    rw [number,both_ok,test_ok]
    exact ⟨local_ok hit,bound,typed⟩
  | field x name typed hit =>
    rw [number,both_ok,test_ok]
    exact ⟨⟨name,typed⟩,slot_ok hit⟩
  | @op d k x y _ _ sp add _ _ lhs rhs l r =>
    cases add with
    | false =>
      change (number id key cx Δ (d+1) (k+3) (.mk (.binary .sub x y) sp)).isSome = true
      rw [number,both_ok,both_ok,test_ok]
      exact ⟨⟨l,r⟩,lhs,rhs⟩
    | true =>
      change (number id key cx Δ (d+1) (k+3) (.mk (.binary .add x y) sp)).isSome = true
      rw [number,both_ok,both_ok,test_ok]
      exact ⟨⟨l,r⟩,lhs,rhs⟩

private theorem condition_ok {t flags} (ok : GuardAt id key cx Δ flags d k e t) :
    (conditionAt id key cx Δ flags d k e).isSome = true := by
  induction ok with
  | lit => rw [conditionAt]; rfl
  | read _ live hit bound typed =>
    rw [conditionAt,both_ok,test_ok]
    exact ⟨local_ok hit,live,bound,typed⟩
  | bindFlag name fresh label note _ _ il ir =>
    rw [conditionAt,fallback]
    left
    rw [both_ok,both_ok,test_ok,followedBy_ok]
    exact ⟨⟨⟨name,fresh,label⟩,flag_ok note⟩,il,ir⟩
  | bindInt name fresh label note l _ ir =>
    rw [conditionAt,fallback]
    right
    rw [both_ok,both_ok,test_ok,followedBy_ok]
    exact ⟨⟨⟨name,fresh,label⟩,int_ok note⟩,number_ok l,ir⟩
  | group _ _ _ ih | neg _ _ ih => rw [conditionAt,Option.isSome_map]; exact ih
  | equal sp _ _ lhs rhs il ir =>
    rw [conditionAt,fallback]
    left
    rw [both_ok,both_ok,test_ok]
    exact ⟨⟨il,ir⟩,lhs,rhs⟩
  | intEq sp a b lhs rhs =>
    rw [conditionAt,fallback]
    right
    rw [both_ok,both_ok,test_ok]
    exact ⟨⟨number_ok a,number_ok b⟩,lhs,rhs⟩
  | lt sp a b lhs rhs =>
    rw [conditionAt,both_ok,both_ok,test_ok]
    exact ⟨⟨number_ok a,number_ok b⟩,lhs,rhs⟩

  | conj sp _ _ lhs rhs il ir =>
    rw [conditionAt,both_ok,both_ok,test_ok]
    exact ⟨⟨il,ir⟩,lhs,rhs⟩

private theorem each_ok {p : SExpr → Prop} {f : ∀ e, Checked (p e)} {es : List SExpr}
    (all : ∀ x ∈ es, (f x).isSome = true) : (each f es).isSome = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [each,both_ok]
    exact ⟨all e (.head _),ih (fun x hx => all x (.tail _ hx))⟩

theorem sound (ok : (build id key cx Δ d k ss e).isSome = true) :
    Body id key cx Δ d k ss e :=
  ((build id key cx Δ d k ss e).get ok).down

theorem complete (ok : Body id key cx Δ d k ss e) :
    (build id key cx Δ d k ss e).isSome = true := by
  induction ok with
  | ret p x label hit n =>
    rw [build,both_ok,both_ok,test_ok]
    exact ⟨⟨label,slot_ok hit⟩,number_ok n⟩
  | require sp g _ ih =>
    have ok := condition_ok g
    rw [build,both_ok]
    exact ⟨ok,ih⟩
  | bind x p pat sp name src dst n _ ih =>
    rw [build,both_ok,both_ok,test_ok]
    exact ⟨⟨⟨name,src,dst⟩,number_ok n⟩,ih⟩
  | block sp outer _ ih => rw [build,Option.isSome_map]; exact ih
  | any sp es _ ih => rw [build,Option.isSome_map]; exact each_ok ih

theorem preserves {s} (ok : (build id key cx Δ d k ss e).isSome = true)
    (layout : Layout s id cx key) : Preserves s d k Δ cx key ss e :=
  (sound ok).preserves layout

end Pipeline.Surface.Tr.Fragment.Preservation.Builder
