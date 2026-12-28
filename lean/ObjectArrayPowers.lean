import ObjectArraySparse
import ObjectCountedPath

/-!
Exact binary64 multiplication by two and subtraction of two.
The sequence reaches the greatest ordinary array index on iteration
32. The next proposed index fails the array-index hypothesis.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.Powers
open Values

open Assign (indexKey)
open CountedLoop (value)
set_option exponentiation.threshold 4096

def index (i : Nat) := 2^(i+1) - 2

def plan (proto : Option ObjectId) : Sparse.Plan :=
  ⟨proto,index,fun i => value (2^(i+1))⟩

def Exact (a b c : Nat) : Prop :=
  ∃ x y z u,
    (Values.Number.ofNat a).finiteUnits = some (false,x) ∧
    (Values.Number.ofNat 2).finiteUnits = some (false,y) ∧
    (Values.Number.ofNat b).finiteUnits = some (false,z) ∧
    (Values.Number.ofNat c).finiteUnits = some (false,u) ∧
    z * 2^1074 = x*y ∧ u+y = z

theorem two (i : Nat) : 2 ≤ 2^(i+1) :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 1 i)

theorem exact {i : Nat} (lt : i < 32) :
    Exact (2^i) (2^(i+1)) (index i) := by
  have n : 2^(i+1) ≤ 2^53 := Nat.pow_le_pow_right (by decide) (Nat.le_trans lt (by decide))
  have k : 2^i ≤ 2^53 :=
    Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_of_lt lt) (by decide))
  refine ⟨_,_,_,_,Number.natural_exact k,Number.natural_exact (by decide),
    Number.natural_exact n,Number.natural_exact (Nat.le_trans (Nat.sub_le ..) n),?_,?_⟩
  · rw [Nat.pow_succ, Nat.mul_right_comm (2^i) 2 (2^1074), Nat.mul_assoc (2^i * 2^1074)]
  · rw [index,← Nat.add_mul,Nat.sub_add_cancel (two i)]

variable {n i : Nat} {proto : Option ObjectId}

theorem valid (proto : Option ObjectId) (limit : n ≤ 32) : Sparse.Valid (plan proto) n := by
  intro i lt
  constructor
  · cases i with
    | zero => exact Nat.le_refl 0
    | succ j =>
      change 2^(j+1) - 2 + 1 ≤ 2^(j+1+1) - 2
      apply Nat.le_sub_of_add_le
      rw [Nat.add_right_comm,Nat.sub_add_cancel (two j),Nat.pow_succ 2 (j+1),Nat.mul_two]
      exact Nat.add_le_add_left (Nat.pow_pos (by decide)) _
  · have bound : 2^(i+1) ≤ 2^32 := Nat.pow_le_pow_right (by decide) (Nat.le_trans lt limit)
    exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right bound 2) (by decide : 2^32 - 2 < maxLength)

theorem at_limit (proto : Option ObjectId) :
    lengthOf ((plan proto).state 32) = some (maxLength,true) ∧
    ((plan proto).state 32).own (indexKey (maxLength-1)) =
      some (.fresh (value (2^32))) ∧ ¬ Sparse.Valid (plan proto) 33 := by
  have ok := (valid proto (Nat.le_refl 32)).built
  exact ⟨ok.length,(ok.saved 31 (by decide)).2,fun bad =>
    (by decide : ¬ index 32 < maxLength) (bad 32 (by decide)).2⟩

end JsProof.Objects.Arrays.Powers
