import NumberArithmetic

/-!
ECMA-262 2025 §6.1.6.2. Infinite sign extension for BigInt bitwise
operators. The negative constructor represents -m-1, whose bits are the
complement of the bits of m. No machine word width enters the proof.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
namespace Big
open Compound.BinaryArithmetic (bitwise)

def digit : Nat → Nat → Bool
  | n, 0 => n % 2 == 1
  | n, k+1 => digit (n/2) k

theorem zero (i : Nat) : digit 0 i = false := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

private theorem pack_low (b : Bool) (n : Nat) :
    digit ((if b then 1 else 0) + 2*n) 0 = b := by
  rw [digit,Nat.add_mul_mod_self_left]
  cases b <;> rfl

private theorem pack_high (b : Bool) (n k : Nat) :
    digit ((if b then 1 else 0) + 2*n) (k+1) = digit n k := by
  have small : (if b then 1 else 0) < 2 := by cases b <;> decide
  rw [digit,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,Nat.zero_add]

private theorem half_lt (small : n < 2^(w+1)) : n/2 < 2^w := by
  rw [Nat.pow_succ] at small
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr small

-- The induction covers every index, even above the materialized bits.
theorem bitwise_digit (op : Bool → Bool → Bool) (empty : op false false = false)
    {w a b : Nat} (x : a < 2^w) (y : b < 2^w) (k : Nat) :
    digit (bitwise op w a b) k = op (digit a k) (digit b k) := by
  induction w generalizing a b k with
  | zero =>
    have ax : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x)
    have by0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ y)
    rw [ax,by0,bitwise,zero,empty]
  | succ w ih =>
    cases k with
    | zero => rw [bitwise,pack_low]; rfl
    | succ k =>
      rw [bitwise,pack_high]
      exact ih (half_lt x) (half_lt y) k

def sign : Int → Bool
  | .ofNat _ => false
  | .negSucc _ => true

def payload : Int → Nat
  | .ofNat n | .negSucc n => n

def signed (negative : Bool) (n : Nat) : Int :=
  if negative then .negSucc n else .ofNat n

def bit (x : Int) (k : Nat) := digit (payload x) k ^^ sign x

def complement (x : Int) := signed (!sign x) (payload x)

theorem signed_bit (s : Bool) (n k : Nat) :
    bit (signed s n) k = (digit n k ^^ s) := by cases s <;> rfl

def masked (op : Bool → Bool → Bool) (a b : Bool) (x y : Bool) :=
  op (x ^^ a) (y ^^ b) ^^ op a b

theorem masked_empty (op : Bool → Bool → Bool) (a b : Bool) :
    masked op a b false false = false := by
  cases a <;> cases b <;> unfold masked <;> simp only [Bool.false_xor,Bool.xor_self]

def combine (op : Bool → Bool → Bool) (x y : Int) :=
  let n := max (payload x) (payload y)
  signed (op (sign x) (sign y))
    (bitwise (masked op (sign x) (sign y)) (n.log2+1) (payload x) (payload y))

theorem combine_bit (op : Bool → Bool → Bool) (x y : Int) (k : Nat) :
    bit (combine op x y) k = op (bit x k) (bit y k) := by
  let n := max (payload x) (payload y)
  have wide : n < 2^(n.log2+1) := Nat.lt_log2_self
  have left := Nat.lt_of_le_of_lt (Nat.le_max_left (payload x) (payload y)) wide
  have right := Nat.lt_of_le_of_lt (Nat.le_max_right (payload x) (payload y)) wide
  rw [combine,signed_bit,bitwise_digit _ (masked_empty _ _ _) left right,masked,bit,bit]
  cases op (sign x) (sign y) <;>
    cases op (digit (payload x) k ^^ sign x) (digit (payload y) k ^^ sign y) <;> rfl

def band := combine (· && ·)
def bxor := combine (· ^^ ·)
def bor := combine (· || ·)

theorem complement_bit (x : Int) (k : Nat) : bit (complement x) k = !bit x k := by
  rw [complement,signed_bit,bit]
  cases sign x <;> cases digit (payload x) k <;> rfl

theorem involution (x : Int) : complement (complement x) = x := by cases x <;> rfl

theorem sign_extension (k : Nat) : bit (-1) k = true := by
  change (digit 0 k ^^ true) = true
  rw [zero]
  rfl

/-- Bound the shift count before materializing the power of two. Negative
counts take the floor of the quotient, also for negative operands. -/
def shift (x y : Int) : Option Int :=
  if y.natAbs ≤ 4096 then
    if y < 0 then some (x / (2 : Int)^y.natAbs)
    else some (x * (2 : Int)^y.natAbs)
  else none

end Big

end JsProof.Test262.BinaryScript
