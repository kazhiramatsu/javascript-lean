import Test262TypedArrayIndexSearch
import ObjectProxyHas

/-!
ECMA-262 (2025) §§10.4.5.3, 10.1.7.1, 10.5.7.
Route into the parent's [[HasProperty]] only for an ordinary
name missing on the initial typed array. A trap may throw or
change the heap. Pure chains agree with the existing dispatcher.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHas
open Values Objects

open TypedArrayIndex (Snapshot Classified route has)
open Proxies

variable {S : Type}

def run (hooks : Presence.Hooks S) (a : Snapshot) (h : Heap S) (k : Key) :
    Option (Outcome S Bool) := do
  match ← route k with
  | .numeric n => return (.normal (a.descriptor n).isSome,h)
  | .ordinary =>
    let o ← h.node a.record.id
    if (o.own k).isSome then return (.normal true,h)
    match o.prototype with
    | none => return (.normal false,h)
    | some j => Presence.run hooks h j k

variable {hooks : Presence.Hooks S} {a : Snapshot} {h : Heap S} {k : Key}
  {n : Number} {o : Object} {j : ObjectId} {answer : Outcome S Bool}

theorem independent (tag : Classified k (.numeric n)) (hooks : Presence.Hooks S)
    (a : Snapshot) (h : Heap S) (fuel : Nat) :
    run hooks a h k = (has a h k fuel).map (fun b => (.normal b,h)) := by
  rw [run,has,TypedArrayIndex.select,tag.run]
  dsimp only [Bind.bind,Option.bind,Pure.pure]
  cases a.descriptor n <;> rfl

theorem delegated (tag : Classified k .ordinary) (node : h.node a.record.id = some o)
    (missing : o.own k = none) (parent : o.prototype = some j) :
    run hooks a h k = some answer ↔ Presence.Executed hooks h j k answer := by
  rw [run,tag.run]
  dsimp only [Bind.bind,Option.bind]
  rw [node]
  dsimp only
  rw [missing]
  change (match o.prototype with
    | none => some (.normal false,h)
    | some i => Presence.run hooks h i k) = some answer ↔ _
  rw [parent]
  exact Presence.run_iff

theorem regular (tag : Classified k .ordinary)
    (node : h.node a.record.id = some o)
    (ordinary : ∀ i, o.prototype = some i → hooks.link h i = .ordinary) :
    run hooks a h k = (has a h k (h.nodes.length+1)).map (fun b => (.normal b,h)) := by
  rw [run,has,TypedArrayIndex.select,tag.run]
  dsimp only [Bind.bind,Option.bind]
  rw [search,node]
  dsimp only
  cases own : o.own k with
  | some d => rfl
  | none =>
    cases parent : o.prototype with
    | none => rfl
    | some i =>
      change Presence.run hooks h i k = _
      rw [Presence.run,ordinary _ parent]
      change Presence.direct h i k = ((search h i k h.nodes.length).map Option.isSome).map
        (fun b => (.normal b,h))
      rw [Presence.direct]
      cases search h i k h.nodes.length <;> rfl

theorem local_hit {d : Descriptor} (tag : Classified k .ordinary)
    (node : h.node a.record.id = some o) (own : o.own k = some d) :
    run hooks a h k = some (.normal true,h) := by
  rw [run,tag.run]
  dsimp only [Bind.bind,Option.bind]
  rw [node]
  dsimp only
  rw [own]
  rfl
end JsProof.Test262.TypedHas
