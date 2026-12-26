import ObjectAssignBox
import NumberPrecision

/-! Array lengths for ECMA-262 (2025) §10.4.2.4. This module covers
Number inputs after the coercion steps. It does not model arbitrary
ToPrimitive effects. Signed zero denotes length zero in both cases. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Arrays
open Values Assign

def maxLength : Nat := 4294967295

def asLength (x : Number) : Option Nat :=
  match x.finiteUnits with
  | none => none
  | some (sign,u) =>
    let n := u / 2^1074
    if n ≤ maxLength ∧ (sign = false ∨ n = 0) ∧ u = n * 2^1074 then some n else none

theorem asLength_iff (x : Number) (n : Nat) :
    asLength x = some n ↔ n ≤ maxLength ∧ ∃ sign,
      x.finiteUnits = some (sign,n*2^1074) ∧ (sign = false ∨ n = 0) := by
  constructor
  · unfold asLength
    cases found : x.finiteUnits with
    | none => intro hit; cases hit
    | some p =>
      obtain ⟨sign,u⟩ := p
      dsimp
      split
      · next h =>
        rintro ⟨⟩
        exact ⟨h.1,sign,by rw [← h.2.2],h.2.1⟩
      · intro hit; cases hit
  · rintro ⟨small,sign,found,ok⟩
    unfold asLength
    rw [found]
    dsimp only
    rw [Nat.mul_div_cancel n (show 0 < 2^1074 from Nat.pow_pos (by decide))]
    exact ite_eq_left ⟨small,ok,rfl⟩

theorem asLength_natural {n : Nat} (small : n ≤ maxLength) :
    asLength (Number.ofNat n) = some n :=
  (asLength_iff _ n).mpr ⟨small,false,Number.natural_exact (Nat.le_trans small (by decide)),Or.inl rfl⟩

def lengthDesc (n : Nat) (writable : Bool) : Descriptor :=
  .data (.primitive (.number (Number.ofNat n))) writable false false

def lengthOf (o : Object) : Option (Nat × Bool) :=
  match o.own lengthKey with
  | some (.data (.primitive (.number x)) writable false false) =>
      (asLength x).map fun n => (n,writable)
  | _ => none

def withLength (o : Object) (n : Nat) (writable : Bool) : Object :=
  o.put lengthKey (lengthDesc n writable)

def Fits (o : Object) (n : Nat) : Prop :=
  ∀ k i d, o.own k = some d → k.arrayIndex = some i → i < n

variable {o : Object} {k : Key} {n i : Nat} {w : Bool}

theorem index_bound (isIndex : k.arrayIndex = some i) : i + 1 ≤ maxLength :=
  ((Key.arrayIndex_iff k i).mp isIndex).1

theorem index_ne_length (isIndex : k.arrayIndex = some i) : k ≠ lengthKey := by
  rintro rfl
  cases isIndex

theorem length_read (o : Object) (w : Bool) (small : n ≤ maxLength) :
    lengthOf (withLength o n w) = some (n,w) := by
  rw [lengthOf,withLength,Object.own_put,lengthDesc]
  dsimp
  rw [asLength_natural small]
  rfl

theorem length_frame (o : Object) (n : Nat) (w : Bool) (other : k ≠ lengthKey) :
    (withLength o n w).own k = o.own k :=
  o.own_put_other other _

theorem Fits.extend (fits : Fits o n) (larger : n ≤ i) (w : Bool) :
    Fits (withLength o i w) i := by
  intro k j d own idx
  rw [length_frame _ _ _ (index_ne_length idx)] at own
  exact Nat.lt_of_lt_of_le (fits _ _ _ own idx) larger

theorem length_bound (ok : lengthOf o = some (n,w)) : n ≤ maxLength := by
  unfold lengthOf at ok
  split at ok
  · obtain ⟨_,got,eq⟩ := Assign.map_some ok
    cases eq
    exact ((asLength_iff _ _).mp got).1
  · cases ok

end JsProof.Objects.Arrays
