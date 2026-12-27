import Test262ClassFactorySyntax

/-!
The host grants fresh, disjoint realms on demand. Their handles and
Error constructors are observed only by reference. A handle exposed on
an instance must be written successfully by ordinary [[Set]] and fetched
by [[Get]] before it can be used to identify the expected TypeError.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

abbrev Domains := List (ObjectId × Domain)

structure World where
  state : Fresh.World := {}
  origins : Domains := []
  handles : Domains := []
  deriving Repr

def attach (s : Fresh.World) (handles : Domains) (id : ObjectId) (domain : Domain) :
    Option (Fresh.World × Domains) := do
  let (obj,h) := s.heap.allocate {}
  let key ← nameKey "realm"
  let (.normal true,after) ← Objects.set Fresh.noCalls h id key (.object obj)
    (.object id) h.nodes.length | none
  return ({s with heap := after},(obj,domain)::handles)

def Attached (s : Fresh.World) (handles : Domains) (id : ObjectId) (domain : Domain)
    (next : Fresh.World) (out : Domains) : Prop :=
  let pair := s.heap.allocate {}
  ∃ key h, nameKey "realm" = some key ∧
    Objects.Set Fresh.noCalls pair.2 id key (.object pair.1)
      (.object id) pair.2.nodes.length (.normal true,h) ∧
    next = {s with heap := h} ∧ out = (pair.1,domain)::handles

theorem attached {s handles id domain next out}
    (ok : attach s handles id domain = some (next,out)) : Attached s handles id domain next out := by
  rw [attach] at ok
  obtain ⟨key,named,ok⟩ := splitBind ok
  obtain ⟨⟨status,h⟩,done,ok⟩ := splitBind ok
  cases status with
  | normal b =>
    cases b with
    | false => cases ok
    | true =>
      cases ok
      exact ⟨key,h,named,set_iff.mpr done,rfl,rfl⟩
  | _ => cases ok

def Expected.resolve (w : World) : Expected → Option Domain
  | .realm domain => some domain
  | .member name => do
    let id ← w.state.object name
    let .object handle ← Fresh.getValue w.state id "realm" | none
    lookup handle w.handles

theorem resolved {w name domain}
    (ok : Expected.resolve w (.member name) = some domain) :
    ∃ id handle, w.state.object name = some id ∧
      Fresh.getValue w.state id "realm" = some (.object handle) ∧
      lookup handle w.handles = some domain := by
  rw [Expected.resolve] at ok
  obtain ⟨id,assigned,ok⟩ := splitBind ok
  obtain ⟨v,read,ok⟩ := splitBind ok
  cases v with
  | object handle => exact ⟨id,handle,assigned,read,ok⟩
  | _ => cases ok
end JsProof.Test262.Classes.Factory
