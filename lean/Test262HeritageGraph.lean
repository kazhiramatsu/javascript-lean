import Test262HeritageSyntax
import Test262ClassElementsRuntime
import ObjectPrototypeWalk

/-!
The projection keeps the constructor's own prototype property and every
prototype edge through the selected base's prototype. No observed target
lies beyond that node. The realm supplies the standard @@hasInstance.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Heritage
open Values Objects Classes

def fromConstructor (h : Store) (target : ObjectId) : Option ObjectId := do
  let .object id ← Elements.readData h target "prototype" | none
  return id

theorem from_get {h target id} (ok : fromConstructor h target = some id)
    (hooks : Calls Memory) (fuel : Nat) :
    ∃ key, nameKey "prototype" = some key ∧
      Objects.get hooks h target key (.object target) (fuel+1) = some (.normal (.object id),h) := by
  unfold fromConstructor at ok
  cases read : Elements.readData h target "prototype" with
  | none => rw [read] at ok; cases ok
  | some value =>
    rw [read] at ok
    cases value with
    | primitive | symbol => cases ok
    | object => cases ok; exact Elements.through_get read hooks fuel

def hasInstance (h : Store) (item ctor : ObjectId) : Option Bool := do
  let target ← fromConstructor h ctor
  let obj ← h.node item
  Prototypes.walk h target obj.prototype h.nodes.length

theorem path_iff {h : Store} {item id : ObjectId} {o : Object}
    (node : h.node item = some o) :
    Prototypes.leads h o.prototype id ↔ Reach h item id := by
  constructor
  · rintro ⟨middle,edge,rfl|tail⟩
    · exact .edge node edge
    · exact .step node edge tail
  · intro path
    cases path with
    | edge n p =>
      cases Option.some.inj (node.symm.trans n)
      exact ⟨_,p,.inl rfl⟩
    | step n p more =>
      cases Option.some.inj (node.symm.trans n)
      exact ⟨_,p,.inr more⟩

theorem membership {h item ctor result} (ok : hasInstance h item ctor = some result) :
    ∃ target, fromConstructor h ctor = some target ∧
      (result = true ↔ Reach h item target) := by
  rw [hasInstance] at ok
  cases found : fromConstructor h ctor with
  | none => rw [found] at ok; cases ok
  | some target =>
    rw [found] at ok
    change (do let obj ← h.node item; Prototypes.walk h target obj.prototype h.nodes.length) =
      some result at ok
    cases node : h.node item with
    | none => rw [node] at ok; cases ok
    | some obj =>
      rw [node] at ok
      change Prototypes.walk h target obj.prototype h.nodes.length = some result at ok
      exact ⟨_,rfl,(Prototypes.walk_iff ok).trans (path_iff node)⟩

def allocateAs (h : Store) (target : ObjectId) : Option (ObjectId × Store) := do
  let proto ← fromConstructor h target
  return h.allocate { prototype := some proto }

theorem allocation {h target id next} (ok : allocateAs h target = some (id,next)) :
    ∃ proto, fromConstructor h target = some proto ∧ h.node id = none ∧
      next.node id = some {prototype := some proto} ∧ Reach next id proto ∧
      ∀ i obj, h.node i = some obj → next.node i = some obj := by
  rw [allocateAs] at ok
  cases lookup : fromConstructor h target with
  | none => rw [lookup] at ok; cases ok
  | some proto =>
    rw [lookup] at ok; cases ok
    have own := Heap.node_allocate h {prototype := some proto}
    exact ⟨proto,rfl,h.allocate_fresh {prototype := some proto},own,.edge own rfl,fun _ _ hit =>
      Heap.allocate_preserves hit {prototype := some proto}⟩

theorem derived_edges {h target id next proto base o}
    (ok : allocateAs h target = some (id,next))
    (read : fromConstructor h target = some proto)
    (subclass : h.node proto = some o) (edge : o.prototype = some base) :
    Reach next id proto ∧ Reach next id base := by
  obtain ⟨p,hit,_,own,sub,keep⟩ := allocation ok
  cases Option.some.inj (hit.symm.trans read)
  exact ⟨sub,.step own rfl (.edge (keep _ _ subclass) edge)⟩

end JsProof.Test262.Heritage
