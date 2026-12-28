import ObjectArrayDescriptor
import ObjectArrayIndex
import ObjectArrayCreate
import ObjectIntegrityOrdinary

/-!
ECMA-262 (2025) §10.4.2.1. A nonexistent property on a
nonextensible array cannot be added. Steps 8–9 reject the definition
before step 10 can extend length. This applies to every descriptor,
including an empty descriptor. Existing indices need separate reasoning.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.Locked
open Values

open Assign (indexKey lengthKey)
open Integrity (close)

def Outside (o : Object) (n : Nat) : Prop :=
  ∀ i, n ≤ i → i < maxLength → o.own (indexKey i) = none

variable {o : Object} {n i k : Nat} {xs : Slots} {proto : Option ObjectId}

theorem past (later : xs.length ≤ i) : slot xs i = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => cases later
    | succ i => exact ih (Nat.le_of_succ_le_succ later)

theorem Outside.build (proto : Option ObjectId) (bound : xs.length ≤ n)
    (small : n ≤ maxLength) : Outside (Arrays.build proto n xs) n := by
  intro i later idx
  rw [build_slot proto n (Nat.le_trans bound small) idx,past (Nat.le_trans bound later)]
  rfl

theorem literal_outside (ok : literal proto xs = some o) : Outside o xs.length := by
  rw [literal] at ok
  split at ok
  next small =>
    cases ok
    exact .build proto (Nat.le_refl _) small
  · cases ok

theorem Outside.inside (fit : Outside o n) (within : i < n) (v : Descriptor) :
    Outside (o.put (indexKey i) v) n := by
  intro j later idx
  have diff : indexKey j ≠ indexKey i := fun eq =>
    Nat.ne_of_gt (Nat.lt_of_lt_of_le within later)
      (indexKey_injective idx (Nat.lt_trans (Nat.lt_of_lt_of_le within later) idx) eq)
  rw [Object.own_put_other _ diff,fit j later idx]

theorem prohibited {key : Key} (missing : o.own key = none) (n : Nat) (w : Bool)
    (d : Properties.Fields) (v : Value) :
    element (close o) n w key d = none ∧ writeElement (close o) n w key v = (false,close o) := by
  have empty : (close o).own key = none := missing
  have closed : (close o).extensible = false := rfl
  constructor
  · unfold element
    rw [empty,closed,Properties.validate]
    split <;> rfl
  · apply write_denied
    rw [Object.replacement,empty,closed];rfl

theorem Outside.refused (fit : Outside o n) (later : n ≤ i) (idx : i < maxLength)
    (w : Bool) (d : Properties.Fields) (v : Value) :
    (indexKey i).arrayIndex = some i ∧
    (close o).own (indexKey i) = none ∧
    element (close o) n w (indexKey i) d = none ∧
    writeElement (close o) n w (indexKey i) v = (false,close o) :=
  ⟨indexKey_parses idx,fit i later idx,prohibited (fit i later idx) n w d v⟩

theorem existing_writable {key : Key} {old : Value} {e c : Bool}
    (current : o.own key = some (.data old true e c)) (inside : eligible n key = false)
    (v : Value) :
    writeElement (close o) n true key v = (true,(close o).put key (.data v true e c)) := by
  apply write_existing _ inside
  rw [Object.replacement,show (close o).own key = _ from current]

end JsProof.Objects.Arrays.Locked
