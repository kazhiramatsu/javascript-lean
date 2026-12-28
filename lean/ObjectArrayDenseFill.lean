import ObjectArrayWrite
import ObjectArrayCreate
import ObjectArrayRangePlan

/-!
Array.prototype.fill from zero after length growth on a fresh,
extensible Array over a clean indexed prototype chain. The proof
expands the ordinary array exotic indexed write at every step and
never evaluates the entire sparse receiver for a concrete size.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.DenseFill
open Values

open Assign (indexKey)
def empty (p : Option ObjectId) := build p 0 []

def state (p : Option ObjectId) (n : Nat) (v : Value) : Nat → Object
  | 0 => withLength (empty p) n true
  | k+1 => (state p n v k).put (indexKey k) (.fresh v)

structure Prefix (p : Option ObjectId) (n : Nat) (v : Value) (k : Nat) : Prop where
  size : lengthOf (state p n v k) = some (n,true)
  openArray : (state p n v k).extensible = true
  proto : (state p n v k).prototype = p
  written : ∀ i, i < k → (state p n v k).own (indexKey i) = some (.fresh v)
  holes : ∀ i, k ≤ i → i < maxLength → (state p n v k).own (indexKey i) = none

variable {p : Option ObjectId} {n i k : Nat} {v : Value}

theorem resized (p : Option ObjectId) (n : Nat) (v : Value) :
    resize (empty p) 0 n = (true,state p n v 0) :=
  resize_grow (Nat.zero_le _) _

theorem zero (small : n ≤ maxLength) : Prefix p n v 0 := by
  refine ⟨length_read _ _ small,rfl,rfl,fun i lt => (by cases lt),?_⟩
  intro i _ hi
  have diff := indexKey_not_length hi
  rw [state,length_frame _ _ _ diff]
  change (if indexKey i = Assign.lengthKey then some (lengthDesc 0 true) else none) = none
  rw [ite_eq_right diff]

theorem Prefix.step (a : Prefix p n v k) (hit : k < n) :
    writeElement (state p n v k) n true (indexKey k) v = (true,state p n v (k+1)) := by
  have small := Nat.lt_of_lt_of_le hit (length_bound a.size)
  have below : eligible n (indexKey k) = false := by
    apply Bool.eq_false_iff.mpr
    intro past
    obtain ⟨j,key,ge⟩ := eligible_iff.mp past
    cases Option.some.inj ((indexKey_parses small).symm.trans key)
    exact Nat.not_le_of_lt hit ge
  apply write_existing true below
  rw [Object.replacement,a.holes k (Nat.le_refl _) small,a.openArray]
  rfl

theorem Prefix.next (a : Prefix p n v k) (hit : k < n) : Prefix p n v (k+1) := by
  have small := Nat.lt_of_lt_of_le hit (length_bound a.size)
  refine ⟨?_,a.openArray,a.proto,?_,?_⟩
  · rw [state,lengthOf,Object.own_put_other _ (Ne.symm (indexKey_not_length small))]
    exact a.size
  · intro j below
    rw [state]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ below) with
    | inl same => subst j;exact Object.own_put _ _ _
    | inr lt =>
      have diff : indexKey j ≠ indexKey k :=
        fun eq => Nat.ne_of_lt lt (indexKey_injective (Nat.lt_trans lt small) small eq)
      rw [Object.own_put_other _ diff]
      exact a.written j lt
  · intro j ge hi
    have diff : indexKey j ≠ indexKey k :=
      fun eq => Nat.ne_of_gt ge (indexKey_injective hi small eq)
    rw [state,Object.own_put_other _ diff]
    exact a.holes j (Nat.le_trans (Nat.le_succ _) ge) hi

theorem built (small : n ≤ maxLength) (within : k ≤ n) : Prefix p n v k := by
  induction k with
  | zero => exact zero small
  | succ k ih => exact (ih (Nat.le_trans (Nat.le_succ _) within)).next within

theorem each (p : Option ObjectId) (v : Value) (small : n ≤ maxLength) (hit : i < n) :
    writeElement (state p n v i) n true (indexKey i) v = (true,state p n v (i+1)) :=
  (built small (Nat.le_of_lt hit)).step hit

theorem complete (p : Option ObjectId) (v : Value) (small : n ≤ maxLength) :
    Prefix p n v n := built small (Nat.le_refl _)

end JsProof.Objects.Arrays.DenseFill
