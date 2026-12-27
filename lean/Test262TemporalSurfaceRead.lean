import Test262TemporalSurface

/-!
The property probe is the last operation. Match every repeated reference,
including the constructor found by looking back through a prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TemporalSurface
open Objects
open GeneratorMeta (V key str ascii)
open IntrinsicOwn (HasSlot Reads)
open IntrinsicType (Callability typeOf)
open ProtoRealm.Read (take word)
open ProxyCall.Read (assertionEnd)

abbrev Tokens := IntrinsicVerify.Tokens
def lexAll := IntrinsicVerify.lexAll

namespace Read
def host (ts : Tokens) : Option (Host × Tokens) := do
  let ts ← take [.word "Temporal"] ts
  if let some ts := take [.dot] ts then
    let (x,ts) ← word ts
    if x == "Now" then return (.now,ts)
    return (.prototype x,← take [.dot,.word "prototype"] ts)
  return (.root,ts)

def helper : List Runtime.Lexeme := [.word "verifyProperty",.lp]

def typed (ts : Tokens) : Option (Site × Tokens) := do
  let (h,t) ← host ts
  let t ← assertionEnd (← take [.comma,.str (ascii "object")] t)
  match h with
  | .root => return (.global,← take (helper ++ [.word "this",.comma,.str (ascii "Temporal")]) t)
  | .now => return (.clock,← take (helper ++ [.word "Temporal",.comma,.str (ascii "Now")]) t)
  | .prototype x =>
    let t ← assertionEnd (← take [.word "assert",.dot,.word "notSameValue",.lp,.word "Temporal",
      .dot,.word x,.dot,.word "prototype",.comma,.word "null"] t)
    return (.prototype x,← take (helper ++ [.word "Temporal",.dot,.word x,.comma,
      .str (ascii "prototype")]) t)

def selection (ts : Tokens) : Option (Site × Tokens) := do
  if let some t := take (IntrinsicVerify.Read.assertion ++ [.word "typeof"]) ts then
    return ← typed t
  let (h,t) ← host (← take helper ts)
  if let some t := take [.comma,.word "Symbol",.dot,.word "toStringTag"] t then
    return (.tag h,t)
  let .prototype x := h | none
  return (.constructorLink x,← take [.comma,.str (ascii "constructor")] t)

def source : Site → IntrinsicVerify.Target
  | .constructorLink x => .path (.field "Temporal" x)
  | _ => .path (.global "Temporal")
end Read

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← Read.selection ts
  let t ← take [.comma,.lc] t
  return ⟨s,← IntrinsicVerify.Read.fields (Read.source s) 5 {} t⟩

def Assumptions {S : Type} (s : Site) (h : Heap S) (calls : Callability)
    (root id : ObjectId) : Prop :=
  match s with
  | .constructorLink x => calls id = true ∧ HasSlot h root (key x) (.data (.object id) true false true)
  | .tag _ => True
  | _ => calls id = false

def Assertions {S : Type} (s : Site) (h : Heap S) (calls : Callability)
    (root id : ObjectId) : Prop :=
  match s with
  | .constructorLink x => Reads h root (key x) (s.original id)
  | .tag _ => True
  | _ => typeOf calls (s.original id) = str "object" ∧ s.original id ≠ .primitive .null

theorem assertions {S : Type} {s : Site} {h : Heap S} {calls : Callability}
    {root id : ObjectId} (live : Assumptions s h calls root id) :
    Assertions s h calls root id := by
  cases s with
  | constructorLink x => exact IntrinsicOwn.HasSlot.read live.2
  | tag _ => trivial
  | _ =>
    have eq : calls id = false := live
    constructor
    · simp only [Site.original,typeOf,eq,Bool.false_eq_true,ite_false]
    · intro bad; cases bad

def Executed {S : Type} (s : Site) (h : Heap S) (calls : Callability)
    (i root id : ObjectId) : Prop :=
  Reads h i s.attr (s.original id) ∧ Assertions s h calls root id ∧
  ∀ call, ∃ t, OutcomeAt s call h i id t ∧ After s h i t ∧
    ∀ u, OutcomeAt s call h i id u → u = t

def Verified (p : Program) : Prop :=
  Matches p ∧ ∀ (S : Type) (h : Heap S) (calls : Callability) (i root id : ObjectId),
    HasSlot h i p.site.attr (p.site.descriptor id) → Assumptions p.site h calls root id →
    Executed p.site h calls i root id

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨matches_check ok,?_⟩
  intro S h calls i root id slot live
  obtain ⟨o,node,own⟩ := slot
  exact ⟨IntrinsicOwn.reads node own,assertions live,fun call => executes p.site call node own⟩

def Site.referencesConstructor : Site → Bool
  | .constructorLink _ => true
  | _ => false

theorem realized {p : Program} (ok : Verified p) :
    ∃ h : Heap Unit, Executed p.site h (fun n => n == 1 && p.site.referencesConstructor) 0 2 1 := by
  let o := ({} : Object).put p.site.attr (p.site.descriptor 1)
  let name := match p.site with
    | .constructorLink x => x
    | _ => "Now"
  let ns := ({} : Object).put (key name) (.data (.object 1) true false true)
  let h : Heap Unit := ⟨[o,{},ns],()⟩
  refine ⟨h,ok.2 Unit h _ 0 2 1 ⟨o,rfl,Object.own_put _ _ _⟩ ?_⟩
  cases eq : p.site with
  | constructorLink x =>
    have en : name = x := by unfold name; rw [eq]
    exact ⟨rfl,ns,rfl,by rw [← en]; exact Object.own_put _ _ _⟩
  | tag _ => trivial
  | _ => rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.TemporalSurface
