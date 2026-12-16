import Pipeline.Surface.Tr.RecordChoice.Numbers

/-! Synthesize the arm evidence, including a check at each call site.
Absence from the resolution table is a refusal even if a declaration
of the same spelling exists. -/
namespace Pipeline.Surface.Tr.RecordChoice
open _root_.Surface TypedTLA Fragment.Calls
open Fragment.Preservation.IntLayout (Entries)

def helper (p : Pair) (cx : Cx) (Δ : TyEnv) (path : Path) (fs outer : Span) (l r : SExpr) :
    (k : Nat) → Option { v : T Δ .int // Call p cx Δ k (invokeAt path fs outer l r) v }
  | k+7 => do
    let pl ← plain cx outer
    match found : cx.resAtRec cx.unit path.span with
    | some (.fn key) =>
      match decl : cx.st.fnDefs.get? key, sig : cx.st.callables.get? key,
          fresh : cx.stack.contains key, recs : cx.recs.lookup key with
      | some (f,u), some (.fn [.int,.int] .int), false, none =>
        match kind : f.kind, free : f.selfParam, ps : f.params, body : f.body with
        | .fn, none, [.mk x _ _,.mk y _ _], .mk [] e _ =>
          let own := enter cx key u
          let Δx := Δ.extend (own.name x.text) .int
          let first ← number p cx Δ 12 (k+1) l
          let last ← number p cx Δx 12 k r
          let ret ← conditional ((own.bind x.text).bind y.text)
            (Δx.extend (own.name y.text) .int) k e
          let site : Resolved cx path outer key f u [.int,.int] .int :=
            ⟨pl.down,found,decl,kind,free,sig,fresh,recs⟩
          return ⟨_,.pair site ps body (enter_avoids cx key u x.text)
            (enter_avoids cx key u y.text)
            first.property last.property ret.property⟩
        | _, _, _, _ => none
      | _, _, _, _ => none
    | _ => none
  | _ => none

def fill (p : Pair) (cx : Cx) (Δ : TyEnv) (k : Nat) (gs : Entries) (base : Option (T Δ S))
    (right : Bool) (c : Column) : Option { t // Fill p cx Δ k gs base right c t } := do
  match hit : gs.find? (·.1.text == c.name) with
  | some (_,some e) =>
    let pl ← plain cx e.sp
    let rhs ← number p cx Δ 12 k e
    return ⟨_,.value hit pl.down rhs.property⟩
  | some (_,none) =>
    match name : cx.locals.lookup c.name with
    | some v =>
      let ty ← typed Δ v .int
      return ⟨_,.short hit name ty.down⟩
    | none => none
  | none =>
    match old : base with
    | some v => return ⟨_,.keep hit old⟩
    | none => none

def spread (cx : Cx) (Δ : TyEnv) : (src : Option SExpr) → Option { b // Base cx Δ src b }
  | none => some ⟨none,.new⟩
  | some (.mk .selfValue s) => do
    let h ← receiver cx Δ s
    return ⟨_,.spread h.down⟩
  | _ => none

def record (p : Pair) (cx : Cx) (Δ : TyEnv) : (k : Nat) → (e : SExpr) →
    Option { t // Arm p cx Δ k e t }
  | k+5, .mk (.struct owner [] gs src) s => do
    let pl ← plain cx s
    let ty ← declared p cx s
    let b ← spread cx Δ src
    let x ← fill p cx Δ k gs b.val false p.a
    let y ← fill p cx Δ k gs b.val true p.b
    return ⟨_,.record owner ⟨pl.down,ty.down,b.property,x.property,y.property⟩⟩
  | _, _ => none

def arm (p : Pair) (cx : Cx) (Δ : TyEnv) : (k : Nat) → (e : SExpr) →
    Option { t // Arm p cx Δ k e t }
  | k+4, .mk (.block (.mk [.let_ (.mk (.path ⟨[x],site⟩) pat) none
      (.mk (.call (.mk (.path path) fs) [.mk none l,.mk none r]) call) stmt] tail inner)) outer => do
    let rhs ← helper p cx Δ path fs call l r k
    let result ← record p (cx.bind x.text) (Δ.extend (cx.name x.text) .int) k tail
    return ⟨_,.bind x site pat stmt inner outer rhs.property result.property⟩
  | k, e => record p cx Δ k e

def build (p : Pair) (cx : Cx) (Δ : TyEnv) (k : Nat) :
    (es : List SExpr) → Option { ts // Arms p cx Δ k es ts }
  | [] => some ⟨[],.nil⟩
  | e :: es => do
    let t ← arm p cx Δ k e
    let ts ← build p cx Δ k es
    return ⟨_,.cons t.property ts.property⟩

theorem unresolved {p cx Δ k path fs outer l r}
    (miss : Cx.resAtRec cx cx.unit path.span = none) :
    (helper p cx Δ path fs outer l r k).isSome = false := by
  cases h : helper p cx Δ path fs outer l r k with
  | none => rfl
  | some v =>
    obtain ⟨_,hit⟩ := v.property.resolution
    rw [miss] at hit
    contradiction

end Pipeline.Surface.Tr.RecordChoice
