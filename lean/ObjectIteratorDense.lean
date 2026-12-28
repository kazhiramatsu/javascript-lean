import ObjectIteratorAppend

/-!
Visible projection of the fresh result array in the iterable,
unmapped branch of Array.from (§23.1.2.1). At each yield the consumer
performs CreateDataPropertyOrThrow at the next index and on completion
performs the separate final Set of length. The same fresh writes refine
Array push in the absence of inherited setters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Dense
open Assign (indexKey)
open Arrays (lengthOf maxLength indexKey_parses indexKey_injective indexKey_not_length)

structure Ready (o : Object) (n : Nat) : Prop where
  extensible : o.extensible = true
  length : lengthOf o = some (n,true)
  absent : ∀ i, n ≤ i → i < maxLength → o.own (indexKey i) = none

variable {S : Type} {o : Object} {n id : Nat} {h : Heap S}

theorem empty (proto : Option ObjectId) : Ready (Arrays.build proto 0 []) 0 := by
  refine ⟨rfl,Arrays.build_length _ _ (Nat.zero_le _),?_⟩
  intro i _ small
  rw [Arrays.build_slot _ _ (Nat.zero_le _) small]
  rfl

theorem Ready.available (ready : Ready o n) : Collect.available o n = true := by
  rw [Collect.available,decide_eq_true ready.length,ready.extensible]
  rfl

def extended (o : Object) (n : Nat) (v : Value) :=
  Arrays.withLength (o.put (indexKey n) (.fresh v)) (n+1) true

theorem create (o : Object) (small : n < maxLength) (v : Value) :
    Arrays.defineSlot o n true (indexKey n) (.fresh v) = some (extended o n v) :=
  Arrays.define_slot_iff.mpr (.inr ⟨n,indexKey_parses small,Nat.le_refl _,rfl,rfl⟩)

theorem Ready.more (ready : Ready o n) (small : n < maxLength) (v : Value) :
    Ready (extended o n v) (n+1) := by
  refine ⟨ready.extensible,Arrays.length_read _ _ small,?_⟩
  intro i lt high
  have ne : indexKey i ≠ indexKey n := fun eq => Nat.ne_of_gt lt (indexKey_injective high small eq)
  rw [Arrays.defined_frame (create _ small _) ne (indexKey_not_length high)]
  exact ready.absent _ (Nat.le_of_lt lt) high

theorem Ready.writable (ready : Ready o n) (small : n < maxLength) (v : Value) :
    Arrays.writeElement o n true (indexKey n) v = (true,extended o n v) :=
  Append.fresh_set small (ready.absent _ (Nat.le_refl _) small) ready.extensible (create _ small _)

theorem Ready.put (ready : Ready o n) (found : h.node id = some o)
    (small : n < maxLength) (v : Value) :
    Collect.put h id n v = some (h.setNode id (extended o n v)) := by
  rw [Collect.put]
  refine Assign.bind_some_iff.mpr ⟨_,found,?_⟩
  rw [ready.available,ready.absent _ (Nat.le_refl _) small,decide_eq_true small]
  exact Assign.bind_some_iff.mpr ⟨(),rfl,Assign.bind_some_iff.mpr ⟨_,create _ small _,rfl⟩⟩

theorem Ready.finish (ready : Ready o n) (found : h.node id = some o) :
    Collect.finish h id n = some (h.setNode id (Arrays.withLength o n true)) := by
  rw [Collect.finish]
  refine Assign.bind_some_iff.mpr ⟨_,found,?_⟩
  rw [ready.available];rfl

theorem Ready.final (ready : Ready o n) :
    Ready (Arrays.withLength o n true) n := by
  refine ⟨ready.extensible,Arrays.length_read _ _ (Arrays.length_bound ready.length),?_⟩
  intro i lo hi
  rw [Arrays.length_frame _ _ _ (indexKey_not_length hi)]
  exact ready.absent i lo hi

end Dense

end JsProof.Objects.Iteration
