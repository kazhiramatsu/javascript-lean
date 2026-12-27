import ObjectArrayCreate

/-! The observable own properties of a new arguments object.
The iterator and callee properties are non-enumerable. Their values
are outside the observation set supported by the Script adapter.
Array indices are initially ordinary, writable data properties. The
length descriptor is configurable and never shrinks the object. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Arguments
open Assign Values

def size (n : Nat) : Descriptor := .data (.primitive (.number (.ofNat n))) true false true

def visible (proto : ObjectId) (xs : List Value) : Object :=
  (Arrays.build (some proto) xs.length (xs.map some)).put lengthKey (size xs.length)

theorem initial_length (proto : ObjectId) (xs : List Value) :
    (visible proto xs).own lengthKey = some (size xs.length) :=
  Object.own_put ..

def atIndex : List Value → Nat → Option Value
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: tail, i+1 => atIndex tail i

theorem actual_slot (xs : List Value) (i : Nat) : Arrays.slot (xs.map some) i = atIndex xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem initial_index (proto : ObjectId) (xs : List Value) (i : Nat)
    (small : xs.length ≤ Arrays.maxLength) (idx : i < Arrays.maxLength) :
    (visible proto xs).own (indexKey i) = (atIndex xs i).map Descriptor.fresh := by
  rw [visible,Object.own_put_other _ (Arrays.indexKey_not_length idx)]
  have bound : (xs.map some).length ≤ Arrays.maxLength := by rw [List.length_map]; exact small
  rw [Arrays.build_slot _ _ bound idx,actual_slot]

theorem length_frame (o : Object) (d : Descriptor) (i : Nat) (idx : i < Arrays.maxLength) :
    (o.put lengthKey d).own (indexKey i) = o.own (indexKey i) :=
  o.own_put_other (Arrays.indexKey_not_length idx) d

theorem index_frame (o : Object) (d : Descriptor) (i : Nat) (idx : i < Arrays.maxLength) :
    (o.put (indexKey i) d).own lengthKey = o.own lengthKey :=
  o.own_put_other (Ne.symm (Arrays.indexKey_not_length idx)) d

end JsProof.Objects.Arguments
