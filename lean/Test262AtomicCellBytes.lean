import Test262AtomicAccessSyntax
import Test262TypedArrayResizeBytes
import Test262TypedArrayFactories

/-!
ECMA-262 2025 §25.4.3.18 ByteListBitwiseOp. The packed integer representation is a sequence of octets. Every stored octet coincides with the operation applied to both input octets in the agent's byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCell
open Objects (Value)
open Objects.TypedArrays (Element Witness Fixed)
open Objects.DataViews (Format Span Stores Bytes octet residue residue_bound zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Op)
open TypedArrayResize (format)

inductive Bit where
  | band | bor | bxor
  deriving Lean.ToExpr, DecidableEq, Repr

def Bit.boolean : Bit → Bool → Bool → Bool
  | .band,x,y => x && y
  | .bor,x,y => x || y
  | .bxor,x,y => Bool.xor x y

def odd (x : Nat) := decide (x%2 = 1)

def Bit.bits (op : Bit) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,x,y =>
    (op.boolean (odd x) (odd y)).toNat + 2 * op.bits n (x/2) (y/2)

theorem bit_small (v : Bool) : v.toNat < 2 := by cases v <;> decide

theorem Bit.bits_bounded (op : Bit) (w x y : Nat) : op.bits w x y < 2^w := by
  induction w generalizing x y with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    let hi := op.bits n (x/2) (y/2)
    let lo := op.boolean (odd x) (odd y)
    have bound : hi + 1 ≤ 2^n := ih _ _
    rw [Nat.pow_succ']
    refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 bound)
    change lo.toNat + 2 * hi < _
    rw [Nat.mul_succ,Nat.add_comm (2*hi)]
    exact Nat.add_lt_add_right (bit_small lo) _

theorem Bit.single (op : Bit) (x y : Nat) (inside : i < w) :
    odd (op.bits w x y / 2^i) = op.boolean (odd (x/2^i)) (odd (y/2^i)) := by
  induction i generalizing x y w with
  | zero =>
    cases w with
    | zero => cases inside
    | succ n =>
      rw [Nat.pow_zero,Nat.div_one,Nat.div_one,Nat.div_one,Bit.bits]
      generalize op.boolean (odd x) (odd y) = value
      rw [odd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bit_small value)]
      cases value <;> rfl
  | succ i ih =>
    cases w with
    | zero => cases inside
    | succ n =>
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,Bit.bits,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (bit_small _),Nat.zero_add,
        ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
      exact ih _ _ (Nat.lt_of_succ_lt_succ inside)

def Bit.apply (op : Bit) (x y : UInt8) : UInt8 :=
  UInt8.ofNat (op.bits 8 x.toNat y.toNat)

theorem Bit.each (op : Bit) (x y : UInt8) (inside : i < 8) :
    odd ((op.apply x y).toNat / 2^i) =
      op.boolean (odd (x.toNat/2^i)) (odd (y.toNat/2^i)) := by
  rw [Bit.apply,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (op.bits_bounded ..)]
  exact op.single _ _ inside

def Bit.zip (op : Bit) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,x,y =>
    (op.apply (UInt8.ofNat x) (UInt8.ofNat y)).toNat + 256 * op.zip n (x/256) (y/256)

theorem Bit.bounded (op : Bit) (w x y : Nat) : op.zip w x y < 256^w := by
  induction w generalizing x y with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    let hi := op.zip n (x/256) (y/256)
    let lo := op.apply (UInt8.ofNat x) (UInt8.ofNat y)
    have small : lo.toNat < 256 := lo.toNat_lt_size
    have bound : hi + 1 ≤ 256^n := ih _ _
    rw [Nat.pow_succ']
    refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 256 bound)
    change lo.toNat + 256 * hi < _
    rw [Nat.mul_succ,Nat.add_comm (256*hi)]
    exact Nat.add_lt_add_right small _

theorem byte_low (lo : UInt8) (hi : Nat) :
    UInt8.ofNat (lo.toNat + 256 * hi) = lo := by
  have eq : (UInt8.ofNat (lo.toNat + 256 * hi)).toNat = lo.toNat := by
    rw [UInt8.toNat_ofNat']
    change _ % 256 = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo.toNat_lt_size]
  exact UInt8.ofNat_toNat.symm.trans ((congrArg UInt8.ofNat eq).trans UInt8.ofNat_toNat)

theorem Bit.shift (op : Bit) (w x y : Nat) :
    op.zip (w+1) x y / 256 = op.zip w (x/256) (y/256) := by
  rw [Bit.zip,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (UInt8.toNat_lt_size _),
    Nat.zero_add]

theorem Bit.nth (op : Bit) (x y : Nat) (inside : i < w) :
    UInt8.ofNat (op.zip w x y / 256^i) =
    op.apply (UInt8.ofNat (x/256^i)) (UInt8.ofNat (y/256^i)) := by
  induction i generalizing x y w with
  | zero =>
    cases w with
    | zero => cases inside
    | succ n =>
      rw [Nat.pow_zero,Nat.div_one,Nat.div_one,Nat.div_one,Bit.zip]
      exact byte_low _ _
  | succ i ih =>
    cases w with
    | zero => cases inside
    | succ n =>
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,Bit.shift,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul]
      exact ih _ _ (Nat.lt_of_succ_lt_succ inside)

theorem Bit.bytewise (op : Bit) (x y : Nat) (little : Bool) (inside : i < w) :
    octet little w (op.zip w x y) i = op.apply (octet little w x i) (octet little w y i) := by
  unfold octet
  apply op.nth
  split
  · exact inside
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt inside) (by decide))

theorem Bit.stored (op : Bit) (x y : Nat) (a : Span) (h : Bytes) (inside : i < a.width) :
    (a.write (op.zip a.width x y) h) a.buffer (a.start+i) =
      op.apply (octet a.little a.width x i) (octet a.little a.width y i) :=
  ((a.stores _ h).inside i inside).trans (op.bytewise x y a.little inside)

end JsProof.Test262.AtomicCell
