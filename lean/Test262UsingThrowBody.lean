import Test262UsingThrowTrial

/-!
Acquire two fresh resources in source order. In an await-using scope the second object exposes only @@dispose, so the captured method must be wrapped. The second acquisition uses the heap from the first lookup. Neither binding is referenced by the callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingThrow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingRun (Ticket Saved)

inductive Exit where
  | empty
  | fresh
  | named (x : String)
  deriving Repr, Lean.ToExpr

structure Block where
  first : Exit
  second : Exit
  last : Exit
  deriving Repr, Lean.ToExpr

inductive Checks where
  | series (x y z : Block)
  | chain (b : Block) (outer inner suppressed : String)
  deriving Repr, Lean.ToExpr

structure Program where
  async : Bool
  checks : Checks
  deriving Repr, Lean.ToExpr

def Exit.method : Exit → ResourceEffect.Body
  | .empty => .result .undef
  | .fresh => .fail none
  | .named x => .fail (some x)

def resource (k : Family) (e : Exit) : ResourceEffect.Literal :=
  ⟨none,[.method k ⟨k == .async,e.method⟩]⟩

def install (f : Frame) (k : Family) (e : Exit) : Option (Ticket × Frame) := do
  let (.object i,t) ← ResourceEffect.literal f (resource k e) | none
  let (ticket,h) ← UsingRun.capture (ResourceEffect.hooks t.env) t.env.family i t.heap
  guard (ticket.wrapped = decide (t.env.family = .async ∧ k = .sync))
  return (ticket,{t with heap:=h})

def Installed (f : Frame) (k : Family) (e : Exit) (ticket : Ticket) (u : Frame) : Prop :=
  ∃ i t, ResourceEffect.literal f (resource k e) = some (.object i,t) ∧
    UsingRun.Captured (ResourceEffect.hooks t.env) t.env.family i t.heap ticket u.heap ∧
    ticket.wrapped = decide (t.env.family = .async ∧ k = .sync) ∧ u.env = t.env

theorem installed {f k e ticket u} (ok : install f k e = some (ticket,u)) :
    Installed f k e ticket u := by
  obtain ⟨⟨v,t⟩,started,rest⟩ := unpack ok
  cases v <;> try cases rest; done
  obtain ⟨⟨tok,h⟩,chosen,rest⟩ := unpack rest
  obtain ⟨_,wrap,last⟩ := unpack rest
  cases last
  exact ⟨_,t,started,UsingRun.captured chosen,gate.mp wrap,rfl⟩

def pending (f : Frame) : Exit → Option (Saved × World)
  | .empty => some (.ok .undef,f.heap)
  | .fresh => do
    let (v,t) ← ResourceEffect.exception f.env f.heap
    return (.error v,t)
  | .named x => do
    let v ← ResourceEffect.lookup f.env f.heap x
    return (.error v,f.heap)

def prepare (b : Block) (f : Frame) : Option Work := do
  let (x,t) ← install f f.env.family b.first
  let (y,u) ← install t .sync b.second
  let (result,h) ← pending u b.last
  return ⟨u.env,[y,x],result,h⟩

def Prepared (b : Block) (f : Frame) (w : Work) : Prop :=
  ∃ x t y u, Installed f f.env.family b.first x t ∧ Installed t .sync b.second y u ∧
    pending u b.last = some (w.prior,w.heap) ∧ w.items = [y,x] ∧ w.env = u.env

theorem prepared {b f w} (ok : prepare b f = some w) : Prepared b f w := by
  obtain ⟨⟨x,t⟩,first,rest⟩ := unpack ok
  obtain ⟨⟨y,u⟩,second,rest⟩ := unpack rest
  obtain ⟨⟨r,h⟩,finish,last⟩ := unpack rest
  cases last
  exact ⟨x,t,y,u,installed first,installed second,finish,rfl,rfl⟩

end JsProof.Test262.UsingThrow
