import Test262ModuleEffects
import ObjectIntegrityCheck
import ObjectPrototype

/-!
ECMA-262 §13.3.12.1. A module has one lazily created import.meta object.
Its identity is a fresh heap address and is independent of the caller.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open ModuleLive

open Objects

-- The default hooks return no properties and leave the new object alone.
-- Entry 0 represents Object.prototype for ordinary empty literal objects.
abbrev Store := Heap Unit
abbrev Cache := List (String × ObjectId)

structure State where
  heap : Store := ⟨[{}],()⟩
  metadata : Cache := []
  deriving Repr

def cached (owner : String) : Cache → Option ObjectId
  | [] => none
  | (name,id)::rest => if owner = name then some id else cached owner rest

def ensure (s : State) (owner : String) : ObjectId × State :=
  match cached owner s.metadata with
  | some id => (id,s)
  | none =>
    let (id,h) := s.heap.allocate {}
    (id,⟨h,(owner,id)::s.metadata⟩)

theorem reuse {s : State} {owner id} (known : cached owner s.metadata = some id) :
    ensure s owner = (id,s) := by
  rw [ensure,known]

theorem initial {s : State} {owner} (fresh : cached owner s.metadata = none) :
    s.heap.node (ensure s owner).1 = none ∧
    (ensure s owner).2.heap.node (ensure s owner).1 = some {} := by
  rw [ensure,fresh]
  exact ⟨s.heap.allocate_fresh {},s.heap.node_allocate {}⟩

theorem save (s : State) (owner : String) :
    cached owner (ensure s owner).2.metadata = some (ensure s owner).1 := by
  cases hit : cached owner s.metadata with
  | some id => rw [reuse hit]; exact hit
  | none =>
    rw [ensure,hit]
    exact ite_eq_left rfl

theorem repeated (s : State) (owner : String) :
    ensure (ensure s owner).2 owner = ((ensure s owner).1,(ensure s owner).2) :=
  reuse (save s owner)

theorem frame (s : State) {owner other : String} (different : other ≠ owner) :
    cached other (ensure s owner).2.metadata = cached other s.metadata := by
  cases hit : cached owner s.metadata with
  | some id => rw [reuse hit]
  | none =>
    rw [ensure,hit]
    exact ite_eq_right different

theorem allocated_distinct {s : State} {a b : String}
    (newA : cached a s.metadata = none) (newB : cached b s.metadata = none) (ne : b ≠ a) :
    (ensure s a).1 ≠ (ensure (ensure s a).2 b).1 := by
  have fresh : cached b (ensure s a).2.metadata = none := (frame s ne).trans newB
  have existsA := (initial newA).2
  have absentB := (initial fresh).1
  intro eq
  rw [← eq,existsA] at absentB
  cases absentB

-- Cached references remain valid across allocations in other modules.
theorem retains {s : State} {i o} (hit : s.heap.node i = some o) (owner : String) :
    (ensure s owner).2.heap.node i = some o := by
  cases h : cached owner s.metadata with
  | none => rw [ensure,h]; exact Heap.allocate_preserves hit {}
  | some id => rw [reuse h]; exact hit

end JsProof.Test262.ModuleMeta
