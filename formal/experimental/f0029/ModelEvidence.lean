import ModelPiece

namespace F0029.Machine
open TypedTLA

/-- Expression evidence is indexed by the exact resolved source term,
before lowering, and the full lexical context at this occurrence. -/
inductive Value : Context → Term → Shape → Type where
  | piece : Piece Γ s t → Value Γ (.piece s) t
  | widen : Value Γ a .nat → Value Γ (.widen a) .int
  | inl (u : Shape) : Value Γ a t → Value Γ (.inl u a) (.sum t u)
  | inr (t : Shape) : Value Γ a u → Value Γ (.inr t a) (.sum t u)
  | negate : Value Γ a .bool → Value Γ (.negate a) .bool
  | conj : Value Γ a .bool → Value Γ b .bool → Value Γ (.conj a b) .bool
  | disj : Value Γ a .bool → Value Γ b .bool → Value Γ (.disj a b) .bool
  | brand (key : String) : Value Γ e t → Value Γ (.brand key e) (.named key t)
  | ascribe (t : Shape) : Value Γ e t → Value Γ (.ascribe t e) t
  | union : Value Γ a (.set t) → Value Γ b (.set t) → Value Γ (.union a b) (.set t)
  | emptySet (t : Shape) : Value Γ (.emptySet t) (.set t)
  | singleton : Value Γ a t → Value Γ (.singleton a) (.set t)
  | insert : Value Γ a t → Value Γ b (.set t) → Value Γ (.insert a b) (.set t)
  | member : Value Γ a t → Value Γ b (.set t) → Value Γ (.member a b) .bool
  | join : Value Γ a t → Value Γ b u → Value Γ (.join a b) (.pair t u)
  | left : Value Γ a (.pair t u) → Value Γ (.left a) t
  | right : Value Γ a (.pair t u) → Value Γ (.right a) u
  | eq : Value Γ a t → Value Γ b t → Value Γ (.eq a b) .bool
  | implies : Value Γ a .bool → Value Γ b .bool → Value Γ (.implies a b) .bool
  | sub : Value Γ a .int → Value Γ b .int → Value Γ (.sub a b) .int
  | range : Value Γ a .int → Value Γ b .int → Value Γ (.range a b) (.set .int)
  | lt : Value Γ a .int → Value Γ b .int → Value Γ (.lt a b) .bool
  | add : Value Γ a .int → Value Γ b .int → Value Γ (.add a b) .int
  | index : Value Γ a (.map k t) → Value Γ b k → Value Γ (.index a b) t
  | update : Value Γ a (.map k t) → Value Γ b k → Value Γ c t →
      Value Γ (.update a b c) (.map k t)
  | len : Value Γ a (.map k t) → Value Γ (.len a) .int
  | atomAt (i : Nat) : Value Γ (.atomAt i) .atom
  | emptyMap (k t : Shape) : Value Γ (.emptyMap k t) (.map k t)
  | times : Value Γ a .int → Value Γ b .int → Value Γ (.times a b) .int
  | quot : Value Γ a .int → Value Γ b .int → Value Γ (.quot a b) .int
  | rem : Value Γ a .int → Value Γ b .int → Value Γ (.rem a b) .int
  | power : Value Γ a (.set k) → Value Γ (.power a) (.set (.set k))
  | flatten : Value Γ a (.set (.set k)) → Value Γ (.flatten a) (.set k)
  | keys : Value Γ a (.map k t) → Value Γ (.keys a) (.set k)
  | allMaps : Value Γ a (.set k) → Value Γ b (.set t) → Value Γ (.allMaps a b) (.set (.map k t))
  | collectSet (x : String) : Value Γ d (.set k) → Value (Context.extend Γ x k) p .bool →
      Value (Context.extend Γ x k) a t → Value Γ (.collectSet x d p a) (.set t)
  | pick (x : String) : Value Γ d (.set k) → Value (Context.extend Γ x k) p .bool →
      Value Γ (.pick x d p) k
  | primary : Value Γ .primary (.set .atom)
  | carrier (name : String) (count : Nat) : Value Γ (.carrier name count) (.set (.named name .atom))
  | diff : Value Γ a (.set t) → Value Γ b (.set t) → Value Γ (.diff a b) (.set t)
  | inter : Value Γ a (.set t) → Value Γ b (.set t) → Value Γ (.inter a b) (.set t)
  | card : Value Γ a (.set t) → Value Γ (.card a) .int
  | select : Value Γ c .bool → Value Γ a t → Value Γ b t → Value Γ (.select c a b) t
  | unbrand (key : String) : Value Γ e (.named key t) → Value Γ (.unbrand key e) t
  | casesOnSum (x y : String) : Value Γ e (.sum a b) → Value (Context.extend Γ x a) l t →
      Value (Context.extend Γ y b) r t → Value Γ (.casesOnSum e x l y r) t
  | bind (x : String) : Value Γ e k → Value (Context.extend Γ x k) b t → Value Γ (.bind x e b) t
  | all (x : String) : Value Γ d (.set k) → Value (Context.extend Γ x k) a .bool →
      Value Γ (.all x d a) .bool
  | tabulate (x : String) : Value Γ d (.set k) → Value (Context.extend Γ x k) a t →
      Value Γ (.tabulate x d a) (.map k t)

inductive Body : Context → Step → Shape → Type where
  | give : Value Γ a t → Body Γ (.give a) t
  | require : Value Γ a .bool → Body Γ b t → Body Γ (.require a b) t
  | call (method x : String) : Value Γ a k → Body (Context.extend Γ x k) b t →
      Body Γ (.call method x k a b) t
  | letVal (x : String) : Value Γ a k → Body (Context.extend Γ x k) b t →
      Body Γ (.letVal x a b) t
  | either : Body Γ a t → Body Γ b t → Body Γ (.either a b) t
  | over (x : String) : Value Γ d (.set k) → Body (Context.extend Γ x k) a t → Body Γ (.over x d a) t

abbrev Result (Γ : Context) (e : Term) := Option (Σ t, Value Γ e t)

def expect (t : Shape) (r : Result Γ e) : Option (Value Γ e t) := do
  let ⟨u,v⟩ ← r
  if h : u = t then some (h ▸ v) else none

def infer (Γ : Context) : (e : Term) → Result Γ e
  | .piece s => do
    let ⟨_,v⟩ ← elaboratePiece Γ s
    return ⟨_,.piece v⟩
  | .widen a => do return ⟨_, .widen (← expect .nat (infer Γ a))⟩
  | .inl t a => do
    let ⟨_, v⟩ ← infer Γ a
    return ⟨_, .inl t v⟩
  | .inr t a => do
    let ⟨_, v⟩ ← infer Γ a
    return ⟨_, .inr t v⟩
  | .negate a => do return ⟨_, .negate (← expect .bool (infer Γ a))⟩
  | .conj a b => do
    return ⟨_, .conj (← expect .bool (infer Γ a)) (← expect .bool (infer Γ b))⟩
  | .disj a b => do
    return ⟨_, .disj (← expect .bool (infer Γ a)) (← expect .bool (infer Γ b))⟩
  | .brand key e => do
    let ⟨_,v⟩ ← infer Γ e
    return ⟨_,.brand key v⟩
  | .ascribe t e => do return ⟨_, .ascribe t (← expect t (infer Γ e))⟩
  | .union a b => do
    let ⟨.set t, v⟩ ← infer Γ a | none
    return ⟨_, .union v (← expect (.set t) (infer Γ b))⟩
  | .emptySet t => some ⟨_, .emptySet t⟩
  | .singleton a => do
    let ⟨_,v⟩ ← infer Γ a
    return ⟨_,.singleton v⟩
  | .insert a b => do
    let ⟨t, x⟩ ← infer Γ a
    return ⟨_, .insert x (← expect (.set t) (infer Γ b))⟩
  | .member a b => do
    let ⟨t, x⟩ ← infer Γ a
    return ⟨_, .member x (← expect (.set t) (infer Γ b))⟩
  | .join a b => do
    let ⟨_, l⟩ ← infer Γ a
    let ⟨_, r⟩ ← infer Γ b
    return ⟨_, .join l r⟩
  | .left a => do
    let ⟨.pair _ _, v⟩ ← infer Γ a | none
    return ⟨_, .left v⟩
  | .right a => do
    let ⟨.pair _ _, v⟩ ← infer Γ a | none
    return ⟨_, .right v⟩
  | .eq a b => do
    let ⟨t, l⟩ ← infer Γ a
    return ⟨_, .eq l (← expect t (infer Γ b))⟩
  | .implies a b => do
    return ⟨_, .implies (← expect .bool (infer Γ a)) (← expect .bool (infer Γ b))⟩
  | .sub a b => do
    return ⟨_, .sub (← expect .int (infer Γ a)) (← expect .int (infer Γ b))⟩
  | .range a b => do
    return ⟨_, .range (← expect .int (infer Γ a)) (← expect .int (infer Γ b))⟩
  | .lt a b => do
    return ⟨_, .lt (← expect .int (infer Γ a)) (← expect .int (infer Γ b))⟩
  | .add a b => do
    return ⟨_, .add (← expect .int (infer Γ a)) (← expect .int (infer Γ b))⟩
  | .index a b => do
    let ⟨.map k _, v⟩ ← infer Γ a | none
    return ⟨_, .index v (← expect k (infer Γ b))⟩
  | .update a b c => do
    let ⟨.map k t, v⟩ ← infer Γ a | none
    return ⟨_, .update v (← expect k (infer Γ b)) (← expect t (infer Γ c))⟩
  | .len a => do
    let ⟨.map _ _, v⟩ ← infer Γ a | none
    return ⟨_, .len v⟩
  | .atomAt i => some ⟨_, .atomAt i⟩
  | .emptyMap k t => some ⟨_, .emptyMap k t⟩
  | .times a b => do return ⟨_, .times (← expect .int (infer Γ a)) (← expect .int (infer Γ b))⟩
  | .quot a b => do return ⟨_, .quot (← expect .int (infer Γ a)) (← expect .int (infer Γ b))⟩
  | .rem a b => do return ⟨_, .rem (← expect .int (infer Γ a)) (← expect .int (infer Γ b))⟩
  | .power a => do
    let ⟨.set _,v⟩ ← infer Γ a | none
    return ⟨_, .power v⟩
  | .flatten a => do
    let ⟨.set (.set _),v⟩ ← infer Γ a | none
    return ⟨_, .flatten v⟩
  | .keys a => do
    let ⟨.map _ _,v⟩ ← infer Γ a | none
    return ⟨_, .keys v⟩
  | .allMaps a b => do
    let ⟨.set _,v⟩ ← infer Γ a | none
    let ⟨.set _,w⟩ ← infer Γ b | none
    return ⟨_, .allMaps v w⟩
  | .collectSet x d p a => do
    let ⟨.set k,v⟩ ← infer Γ d | none
    let h ← expect .bool (infer (Γ.extend x k) p)
    let ⟨_,w⟩ ← infer (Γ.extend x k) a
    return ⟨_, .collectSet x v h w⟩
  | .pick x d p => do
    let ⟨.set k,v⟩ ← infer Γ d | none
    return ⟨_, .pick x v (← expect .bool (infer (Γ.extend x k) p))⟩
  | .primary => some ⟨_,.primary⟩
  | .carrier name count => some ⟨_,.carrier name count⟩
  | .diff a b => do
    let ⟨.set t,v⟩ ← infer Γ a | none
    return ⟨_,.diff v (← expect (.set t) (infer Γ b))⟩
  | .inter a b => do
    let ⟨.set t,v⟩ ← infer Γ a | none
    return ⟨_,.inter v (← expect (.set t) (infer Γ b))⟩
  | .card a => do
    let ⟨.set _,v⟩ ← infer Γ a | none
    return ⟨_,.card v⟩
  | .select c a b => do
    let h ← expect .bool (infer Γ c)
    let ⟨t,v⟩ ← infer Γ a
    return ⟨_,.select h v (← expect t (infer Γ b))⟩
  | .unbrand key e => do
    let ⟨.named k _,v⟩ ← infer Γ e | none
    if eq : k = key then some ⟨_,.unbrand key (eq ▸ v)⟩ else none
  | .casesOnSum e x l y r => do
    let ⟨.sum a b,v⟩ ← infer Γ e | none
    let ⟨t,left⟩ ← infer (Γ.extend x a) l
    return ⟨_,.casesOnSum x y v left (← expect t (infer (Γ.extend y b) r))⟩
  | .bind x e b => do
    let ⟨k,v⟩ ← infer Γ e
    let ⟨_,w⟩ ← infer (Γ.extend x k) b
    return ⟨_,.bind x v w⟩
  | .all x d a => do
    let ⟨.set k,v⟩ ← infer Γ d | none
    return ⟨_, .all x v (← expect .bool (infer (Γ.extend x k) a))⟩
  | .tabulate x d a => do
    let ⟨.set k,v⟩ ← infer Γ d | none
    let ⟨_, w⟩ ← infer (Γ.extend x k) a
    return ⟨_, .tabulate x v w⟩

def check (Γ : Context) (t : Shape) : (b : Step) → Option (Body Γ b t)
  | .give a => do return .give (← expect t (infer Γ a))
  | .require a b => do return .require (← expect .bool (infer Γ a)) (← check Γ t b)
  | .call key x k a b => do
    return .call key x (← expect k (infer Γ a)) (← check (Γ.extend x k) t b)
  | .letVal x a b => do
    let ⟨k,v⟩ ← infer Γ a
    return .letVal x v (← check (Γ.extend x k) t b)
  | .either a b => do return .either (← check Γ t a) (← check Γ t b)
  | .over x d a => do
    let ⟨.set k, v⟩ ← infer Γ d | none
    return .over x v (← check (Γ.extend x k) t a)

theorem Value.complete (v : Value Γ e t) : infer Γ e = some ⟨t,v⟩ := by
  induction v with
  | piece p => simp [infer, p.complete]
  | _ => simp_all [infer, expect]

theorem Body.complete (v : Body Γ a t) : check Γ t a = some v := by
  induction v with
  | give h => simp [check, h.complete, expect]
  | require h _ ih | call _ _ h _ ih => simp [check, h.complete, expect, ih]
  | letVal _ h _ ih | over _ h _ ih => simp [check, h.complete, ih]
  | _ => simp_all [check]

end F0029.Machine
