import Test262IntlSurfaceData

/-!
Read an own slot before probing it. If the source also mentions the
namespace function, the ordinary lookup and typeof observation must agree
with the identity used by the probe. Exhibit a concrete initial heap as
well as quantifying over all conforming heaps.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSurface
open Objects
open GeneratorMeta (V key str ascii)
open IntrinsicOwn (HasSlot Reads)
open IntrinsicType (Callability typeOf)
open ProtoRealm.Read (take word)
open ProxyCall.Read (assertionEnd)

abbrev Tokens := IntrinsicVerify.Tokens
def lexAll := IntrinsicVerify.lexAll

namespace Read
def helper : List Runtime.Lexeme := [.word "verifyProperty",.lp,.word "Intl"]
def tag : List Runtime.Lexeme := [.comma,.word "Symbol",.dot,.word "toStringTag"]

def select (ts : Tokens) : Option (Site × Tokens) := do
  if let some t := take (IntrinsicVerify.Read.assertion ++ [.word "typeof",.word "Intl",.dot]) ts then
    let (x,t) ← word t
    let t ← assertionEnd (← take [.comma,.str (ascii "function")] t)
    return (.member x,← take (helper ++ [.comma,.str (ascii x)]) t)
  let t ← take helper ts
  -- A direct verifyProperty need not have an explicit typeof prelude.
  -- The descriptor checker still requires the value to name this same member.
  if let some t := take [.comma,.str (ascii "Locale")] t then return (.member "Locale",t)
  if let some t := take tag t then return (.tag none,t)
  let (x,t) ← word (← take [.dot] t)
  if let some t := take [.comma,.str (ascii "prototype")] t then return (.prototype x,t)
  let t ← take [.dot,.word "prototype"] t
  if let some t := take tag t then return (.tag (some x),t)
  return (.back x,← take [.comma,.str (ascii "constructor")] t)

def source : Site → IntrinsicVerify.Target
  | .member x | .back x => .path (.field "Intl" x)
  | _ => .path (.global "Intl")
end Read

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← Read.select ts
  let t ← take [.comma,.lc] t
  return ⟨s,← IntrinsicVerify.Read.fields (Read.source s) 5 {} t⟩

def Assumptions {S : Type} (s : Site) (h : Heap S) (calls : Callability)
    (i root id : ObjectId) : Prop :=
  match s with
  | .member _ => i = root ∧ calls id = true
  | .back x => HasSlot h root (key x) (.data (.object id) true false true)
  | _ => True

def Assertions {S : Type} (s : Site) (h : Heap S) (calls : Callability)
    (root id : ObjectId) : Prop :=
  match s with
  | .member x => Reads h root (key x) (s.old id) ∧ typeOf calls (s.old id) = str "function"
  | .back x => Reads h root (key x) (s.old id)
  | _ => True

theorem assertions {S : Type} {s : Site} {h : Heap S} {calls : Callability}
    {i root id : ObjectId} (read : Reads h i s.attr (s.old id))
    (live : Assumptions s h calls i root id) : Assertions s h calls root id := by
  cases s with
  | member x =>
    obtain ⟨rfl,yes⟩ := live
    exact ⟨read,by simp only [Site.old,typeOf,yes,ite_true]⟩
  | back x => exact IntrinsicOwn.HasSlot.read live
  | _ => trivial

def Executed {S : Type} (s : Site) (h : Heap S) (calls : Callability)
    (i root id : ObjectId) : Prop :=
  Reads h i s.attr (s.old id) ∧ Assertions s h calls root id ∧
  ∀ call, ∃ t, DataProbe.Outcome (s.slot id) call h i t ∧ DataProbe.After (s.slot id) h i t ∧
    ∀ u, DataProbe.Outcome (s.slot id) call h i u → u = t

def Verified (p : Program) : Prop :=
  Matches p ∧ ∀ (S : Type) (h : Heap S) (calls : Callability) (i root id : ObjectId),
    HasSlot h i p.site.attr (p.site.slot id).descriptor → Assumptions p.site h calls i root id →
    Executed p.site h calls i root id

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨matches_check ok,?_⟩
  intro S h calls i root id slot live
  obtain ⟨o,node,own⟩ := slot
  have read : Reads h i p.site.attr (p.site.old id) := IntrinsicOwn.reads node own
  refine ⟨read,assertions read live,fun call =>
    DataProbe.executes (p.site.slot id) call node own ?_ (different _ _)⟩
  cases p.site <;> intro no <;> first | rfl | cases no

def Site.root : Site → ObjectId
  | .member _ => 0
  | _ => 2

theorem realized {p : Program} (ok : Verified p) :
    ∃ h : Heap Unit, Executed p.site h (fun n => n == 1 && p.site.writable) 0 p.site.root 1 := by
  let o := ({} : Object).put p.site.attr (p.site.slot 1).descriptor
  let name := match p.site with
    | .back x => x
    | _ => "Collator"
  let ns := ({} : Object).put (key name) (.data (.object 1) true false true)
  let h : Heap Unit := ⟨[o,{},ns],()⟩
  refine ⟨h,ok.2 Unit h _ 0 p.site.root 1 ⟨o,rfl,Object.own_put _ _ _⟩ ?_⟩
  cases eq : p.site with
  | member x => exact ⟨rfl,rfl⟩
  | back x =>
    have en : name = x := by unfold name; rw [eq]
    exact ⟨ns,rfl,by rw [← en]; exact Object.own_put _ _ _⟩
  | _ => trivial

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.IntlSurface
