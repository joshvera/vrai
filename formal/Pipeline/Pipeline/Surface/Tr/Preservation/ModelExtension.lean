import Pipeline.Surface.Tr.Preservation.ModelAssembly
import Pipeline.Surface.Tr.Preservation.Source

/-! Experimental F0019 / #249. The source chooses a declaration by the
winning path, independently of resolution and of the translated model.
The only action obligations are for the two selected bodies in the
child's environment. The number of parents does not occur in them. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Extension
open _root_.Surface TypedTLA
open _root_.Surface.Check (modelKey St)

inductive Expansion (st : St) (v : View) : Settings → Nat → Prop
  | directOnly (absent : v "spec" = none) : Expansion st v (direct v) 0
  | spec {xs ys : List Entry} {sp : SpecItem} {p : _root_.Surface.Path}
      {loc : Span} {after : St} {u : Nat}
      (splitAt : st.model.entries = xs ++ .spec p loc :: ys)
      (single : "spec" ∉ (xs ++ ys).map modelKey)
      (found : (Check.findSpec p).run { st with cur := 0 } = .ok ((sp,u),after))
      (separate : ∀ k, direct v k = none ∨ settingIn sp.entries k = none) :
      Expansion st v (withSpec v sp) u

/-- The file is the input of resolveModel, after effect resolution. -/
structure Chain (f : _root_.Surface.File) (m : ModelItem) (ps : Models) : Prop where
  unique : distinct (Effects.models f)
  target : find (Effects.models f) m.name.text = some m
  links : Links (Effects.models f) [m] m ps
  depth : ps.length < checkDepth
  layers : Layers (m :: ps).reverse

variable {st : St} {f : _root_.Surface.File} {m : ModelItem} {ps : Models}
  {q : Settings} {u : Nat} {c : Check.Ty} {S : Ty} {x : Checks S}

theorem Chain.recorded (h : Chain f m ps)
    (record : Check.resolveModel f m.name.text = .ok st.model) :
    Represents st.model.entries (compose (m :: ps).reverse) := by
  obtain ⟨es,eq,ok⟩ := resolve h.unique h.target h.links h.depth h.layers
  rw [Except.ok.inj (record.symm.trans eq)]
  exact ok

theorem Expansion.read {v : View} (e : Expansion st v q u)
    (h : Represents st.model.entries v) : Readings st q u := by
  cases e with
  | directOnly absent => exact plain h absent
  | spec cut one found sep => exact inheritedSpec h cut one found sep

def declarations (f : _root_.Surface.File) : List Binding :=
  f.items.flatMap fun
    | .impl i => i.items.map fun fn => ⟨[i.ty.text,fn.name.text],fn⟩
    | .fn fn => [⟨[fn.name.text],fn⟩]
    | _ => []

def select (f : _root_.Surface.File) (q : Settings) (k : String) : Option Binding := do
  let some (.mk (.path p) _) := q k | none
  (declarations f).find? (·.path == p.segments.map (·.text))

/-- Source observations at a selected action. An absent reference is
different from a disabled action and from an error in the action. -/
abbrev Eval := Binding → Option Record → Raw

def fragment (s : Schema) : Eval :=
  fun b r => run s b ((r.map (entry b.decl)).getD [])

def observe (f : _root_.Surface.File) (q : Settings) (ev : Eval)
    (k : String) (r : Option Record) : Option Raw :=
  (select f q k).map fun b => ev b r

/-- The declared columns determine the target value. Assignments may
differ outside those columns. -/
structure Packing (α : Type) where
  row : α → Record
  encode : α → Val
  consistent : ∀ d e, row d = row e → encode d = encode e

variable {α : Type} {p : Packing α} {ev : Eval}

def Ordered (p : Packing α) (raw : Raw) (out : List Val × Bool) : Prop :=
  ∃ ds : List α, raw.1 = ds.map p.row ∧ out.1 = ds.map p.encode ∧ raw.2 = out.2

def Reaches (p : Packing α) (src : Option Raw) (v : Val) : Prop :=
  ∃ raw d, src = some raw ∧ p.row d ∈ raw.1 ∧ p.encode d = v

theorem Ordered.reaches {raw : Raw} {out : List Val × Bool} (h : Ordered p raw out) (v : Val) :
    v ∈ out.1 ↔ Reaches p (some raw) v := by
  obtain ⟨ds,src,tgt,_⟩ := h
  rw [tgt]
  constructor
  · intro mem
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp mem
    exact ⟨raw,d,rfl,src ▸ List.mem_map_of_mem hd,eq⟩
  · rintro ⟨_,d,eq,mem,rfl⟩
    cases eq
    rw [src] at mem
    obtain ⟨e,he,same⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨e,he,p.consistent e d same⟩

/-- Match source and recorded declarations. The key and unit come from
the checker. The declaration comes from the source path. -/
structure Selected (f : _root_.Surface.File) (q : Settings) (st : St) (u : Nat)
    (k : String) (b : Binding) (fn : ResolvedFn) : Prop where
  source : select f q k = some b
  recorded : Points st q u k fn
  decl : fn.1 = b.decl

def Agrees (p : Packing α) (src : Option Raw) (out : List Val × Bool) :=
  ∃ raw, src = some raw ∧ Ordered p raw out

structure Preserved (f : _root_.Surface.File) (q : Settings) (ev : Eval)
    (p : Packing α) (M : Pipeline.Model) : Prop where
  initial : Agrees p (observe f q ev "init" none) (M.evA (fun _ => none) M.init)
  steps : ∀ d, Agrees p (observe f q ev "next" (some (p.row d)))
    (M.evA (Pipeline.Model.env (p.encode d)) M.next)

theorem Preserved.init {M} (h : Preserved f q ev p M) (v : Val) :
    M.Init v ↔ Reaches p (observe f q ev "init" none) v := by
  obtain ⟨raw,eq,ok⟩ := h.initial
  rw [eq]
  exact ok.reaches v

theorem Preserved.next {M} (h : Preserved f q ev p M) (d : α) (v : Val) :
    M.Next (p.encode d) v ↔ Reaches p (observe f q ev "next" (some (p.row d))) v := by
  obtain ⟨raw,eq,ok⟩ := h.steps d
  rw [eq]
  exact ok.reaches v

/-- Covers one or more layers with the same two action proofs. In particular
a shadowed action needs no translation or semantic premise. -/
theorem preserves {i n : ResolvedFn} {bi bn : Binding}
    (chain : Chain f m ps) (record : Check.resolveModel f m.name.text = .ok st.model)
    (expansion : Expansion st (compose (m :: ps).reverse) q u)
    (no : st.effects = []) (state : stateOf st = .ok (c,S))
    (init : Selected f q st u "init" bi i) (next : Selected f q st u "next" bn n)
    (built : Built st q u i.2.1 c x)
    (first : ∃ a, stepActOf st S (bi.decl,i.2) (fun _ => none) false = .ok a ∧
      Ordered p (ev bi none) (evalActionM elabCfg (fun _ => none) a.a))
    (later : ∃ b, stepActOf st S (bn.decl,n.2) (Pipeline.Model.selfTy S) true = .ok b ∧ ∀ d,
      Ordered p (ev bn (some (p.row d))) (evalActionM elabCfg (Pipeline.Model.env (p.encode d)) b.a)) :
    Represents st.model.entries (compose (m :: ps).reverse) ∧ (∀ k, setting st k = q k) ∧
    ∃ t a b, trModel st = .ok t ∧ t.S = S ∧ t.M = x.model a b ∧ Preserved f q ev p t.M := by
  have repr := chain.recorded record
  have r := expansion.read repr
  obtain ⟨a,start,initial⟩ := first
  obtain ⟨b,step,steps⟩ := later
  rw [← init.decl] at start
  rw [← next.decl] at step
  obtain ⟨t,ok,ty,eq⟩ := assemble r no init.recorded next.recorded state built start step
  refine ⟨repr,r.setting,t,a,b,ok,ty,eq,?_⟩
  rw [eq]
  constructor
  · exact ⟨_,by rw [observe,init.source]; rfl,initial⟩
  · intro d
    exact ⟨_,by rw [observe,next.source]; rfl,steps d⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Extension
