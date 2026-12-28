import ObjectIteratorDense

/-!
For every bounded finite stream, the fresh result has the stream's
length, exact own data slots and no additional array indices. Earlier
slots survive subsequent property definitions and the length write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Dense
open Assign (indexKey)
open Arrays (lengthOf maxLength indexKey_injective indexKey_not_length)

variable {S : Type} {o : Object} {n id : Nat} {h : Heap S}

def lookup : List Value → Nat → Option Value
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => lookup xs i

theorem beyond {xs : List Value} {i : Nat} (lo : xs.length ≤ i) :
    lookup xs i = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ xs ih =>
    cases i with
    | zero => cases lo
    | succ j => exact ih (Nat.le_of_succ_le_succ lo)

structure Stored (xs : List Value) (t : Object) (n : Nat) : Prop where
  ready : Ready t (n+xs.length)
  fields : ∀ i, i < xs.length → t.own (indexKey (n+i)) = (lookup xs i).map Descriptor.fresh

theorem Ready.stream (ready : Ready o n) (found : h.node id = some o) {xs : List Value}
    (small : n+xs.length ≤ maxLength) :
    ∃ u t, Append.go id h n xs = some u ∧ u.node id = some t ∧ Stored xs t n ∧
      (∀ i, i < n → t.own (indexKey i) = o.own (indexKey i)) := by
  induction xs generalizing n o h with
  | nil =>
    refine ⟨_,_,ready.finish found,Heap.node_setNode found _,⟨ready.final,?_⟩,?_⟩
    · intro i bad;cases bad
    · intro i lt
      exact Arrays.length_frame _ _ _ (indexKey_not_length (Nat.lt_of_lt_of_le lt small))
  | cons v xs ih =>
    have len : n+(v::xs).length = n+1+xs.length := by
      rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    rw [len] at small
    have room : n < maxLength := Nat.le_trans (Nat.le_add_right _ _) small
    obtain ⟨u,t,ran,someT,stored,old⟩ := ih (ready.more room v) (Heap.node_setNode found _) small
    refine ⟨u,t,Assign.bind_some_iff.mpr ⟨_,ready.put found room v,ran⟩,
      someT,⟨len.symm ▸ stored.ready,?_⟩,?_⟩
    · intro i lt
      cases i with
      | zero =>
        rw [Nat.add_zero,old _ (Nat.lt_succ_self _)]
        exact Arrays.defined_slot (create _ room _)
      | succ i =>
        rw [← Nat.add_assoc,Nat.add_right_comm]
        exact stored.fields i (Nat.lt_of_succ_lt_succ lt)
    · intro i lt
      have idx := Nat.lt_trans lt room
      have ne : indexKey i ≠ indexKey n :=
        fun eq => Nat.ne_of_lt lt (indexKey_injective idx room eq)
      rw [old i (Nat.lt_succ_of_lt lt)]
      exact Arrays.defined_frame (create _ room _) ne (indexKey_not_length idx)

def fresh (h : Heap S) (proto : Option ObjectId) :=
  h.allocate (Arrays.build proto 0 [])

structure Result (h : Heap S) (proto : Option ObjectId) (xs : List Value)
    (u : Heap S) (t : Object) : Prop where
  construction : Arrays.construct proto [] = some (Arrays.build proto 0 [])
  newId : h.node (fresh h proto).1 = none
  writes : Append.go (fresh h proto).1 (fresh h proto).2 0 xs = some u
  done : u.node (fresh h proto).1 = some t
  length : lengthOf t = some (xs.length,true)
  cell : ∀ i, i < maxLength → t.own (indexKey i) = (lookup xs i).map Descriptor.fresh

theorem materialize (h : Heap S) (proto : Option ObjectId) {xs : List Value}
    (small : xs.length ≤ maxLength) : ∃ u t, Result h proto xs u t := by
  have bound : 0+xs.length ≤ maxLength := by rw [Nat.zero_add];exact small
  obtain ⟨u,t,steps,found,stored,_⟩ :=
    (empty proto).stream (h.node_allocate _) bound
  have size := stored.ready
  rw [Nat.zero_add] at size
  refine ⟨u,t,Arrays.construct_empty _,h.allocate_fresh _,steps,found,size.length,?_⟩
  intro i valid
  by_cases lo : i < xs.length
  · have field := stored.fields i lo
    rw [Nat.zero_add] at field
    exact field
  · have hi := Nat.le_of_not_lt lo
    rw [size.absent i hi valid,beyond hi];rfl

theorem unique {proto xs u v p q} (a : Result h proto xs u p) (b : Result h proto xs v q) :
    u = v ∧ p = q := by
  cases Option.some.inj (a.writes.symm.trans b.writes)
  exact ⟨rfl,Option.some.inj (a.done.symm.trans b.done)⟩

end Dense

end JsProof.Objects.Iteration
