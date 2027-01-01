import JSourceStringAllocated

/-! Discharge the signed conversion and formatting premises on small
input keys. No assumption about a general decimal parser is used. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)

set_option exponentiation.threshold 4096

/-- Exact division of a representable small integer by the fixed
scale of the binary64 model. -/
theorem ByteIndex.truncated_of_nat {i : Nat} (small : i < 2147483648) :
    signed32 (truncated (.ofNat i)) = i := by
  rw [truncated, Number.natural_exact (show i ≤ 2^53 from by omega)]
  change signed32 (Int.ofNat (i * 2^1074 / 2^1074)) = _
  rw [Nat.mul_div_cancel i (Nat.pow_pos (by decide))]
  exact underSignBit small

def ByteIndex.spaces (n : Nat) :=
  [9,10,11,12,13,32,160,5760,6158,8232,8233,8239,8287,12288,65279].contains n ||
    (8192 ≤ n && n ≤ 8202)

theorem ByteIndex.numeral {i : Nat} (s : String) (small : i < 2147483648)
    (lexical : malformedNumberText (ByteIndex.digits i) = false)
    (trim : (((ByteIndex.digits i).dropWhile ByteIndex.spaces).reverse.dropWhile
      ByteIndex.spaces).reverse = ByteIndex.digits i)
    (full : (ByteIndex.digits i).isEmpty = false)
    (ascii : (ByteIndex.digits i).any (· > 127) = false)
    (encoded : String.ofList ((ByteIndex.digits i).map Char.ofNat) = s)
    (decimal : s.toLower.startsWith "0x" = false)
    (num : decimalParts s = some (.ofNat i))
    (printed : text (numberString (.ofNat i)) = units (ByteIndex.digits i)) :
    ByteIndex.Arithmetic i := by
  have h : fromText (ByteIndex.digits i) = .ofNat i := by
    rw [fromText, lexical, ite_eq_right (by decide)]
    unfold fromTextUnchecked
    unfold ByteIndex.spaces at trim
    simp only [trim,full,ascii,encoded,decimal,num,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  exact ⟨by rw [h,ByteIndex.truncated_of_nat small],printed⟩

local macro "plain_index " lit:str " at " k:num : tactic => `(tactic| (
  apply ByteIndex.numeral $lit (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) _
    (by apply (T.beq_iff _ _).mp; decide +kernel)
  have splits : ($lit : String).splitOn "e" = [$lit] ∧ ($lit : String).splitOn "." = [$lit] := by
    constructor
    all_goals
      rw [String.splitOn,ite_eq_right (by decide)]
      repeat'
        rw [String.splitOnAux]
        first
        | rw [ite_eq_left (by decide +kernel)]
          decide +kernel
        | rw [ite_eq_right (by decide +kernel),ite_eq_right (by decide +kernel)]
  have magnitude : ($lit : String).toNat? = some ($k : Nat) := by
    simp only [String.toNat?,String.Slice.toNat?,String.Slice.isNat,
      String.Slice.forIn_eq_forIn_toList,String.Slice.foldl_eq_foldl_toList,String.copy_toSlice]
    decide +kernel
  have lower : ($lit : String).toLower = $lit := by decide +kernel
  have plus : ($lit : String).startsWith "+" = false := by decide +kernel
  have minus : ($lit : String).startsWith "-" = false := by decide +kernel
  have exp : "0".startsWith "+" = false := by decide +kernel
  have head : [$lit].headD "" = $lit := rfl
  have rest (s : String) : [$lit][1]?.getD s = s := rfl
  have app : ($lit : String) ++ "" = $lit := by decide +kernel
  unfold decimalParts
  simp only [minus,plus,exp,lower,Bool.false_or,Bool.false_eq_true,↓reduceIte,
    splits.1,splits.2,head,rest,app,exponentZero,magnitude]
  decide +kernel))

theorem ByteIndex.zero : ByteIndex.Arithmetic 0 := by plain_index "0" at 0
theorem ByteIndex.one : ByteIndex.Arithmetic 1 := by plain_index "1" at 1
theorem ByteIndex.two : ByteIndex.Arithmetic 2 := by plain_index "2" at 2
theorem ByteIndex.three : ByteIndex.Arithmetic 3 := by plain_index "3" at 3
theorem ByteIndex.four : ByteIndex.Arithmetic 4 := by plain_index "4" at 4
theorem ByteIndex.five : ByteIndex.Arithmetic 5 := by plain_index "5" at 5
theorem ByteIndex.six : ByteIndex.Arithmetic 6 := by plain_index "6" at 6
theorem ByteIndex.seven : ByteIndex.Arithmetic 7 := by plain_index "7" at 7
theorem ByteIndex.eight : ByteIndex.Arithmetic 8 := by plain_index "8" at 8
theorem ByteIndex.nine : ByteIndex.Arithmetic 9 := by plain_index "9" at 9
theorem ByteIndex.last_safe : ByteIndex.Arithmetic 2147483647 := by
  plain_index "2147483647" at 2147483647

theorem ByteIndex.single_digit {i : Nat} (small : i < 10) : ByteIndex.Arithmetic i := by
  have oneOf : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases oneOf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ByteIndex.zero
  · exact ByteIndex.one
  · exact ByteIndex.two
  · exact ByteIndex.three
  · exact ByteIndex.four
  · exact ByteIndex.five
  · exact ByteIndex.six
  · exact ByteIndex.seven
  · exact ByteIndex.eight
  · exact ByteIndex.nine

theorem ByteIndex.excluded {i : Nat} (large : 2147483648 ≤ i) : ¬ ByteIndex.Arithmetic i :=
  fun ok => Nat.not_lt.mpr large (ByteIndex.small ok)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.truncated_of_nat
#print axioms JsProof.JSCert.Source.ByteIndex.numeral
#print axioms JsProof.JSCert.Source.ByteIndex.zero
#print axioms JsProof.JSCert.Source.ByteIndex.one
#print axioms JsProof.JSCert.Source.ByteIndex.two
#print axioms JsProof.JSCert.Source.ByteIndex.three
#print axioms JsProof.JSCert.Source.ByteIndex.four
#print axioms JsProof.JSCert.Source.ByteIndex.five
#print axioms JsProof.JSCert.Source.ByteIndex.six
#print axioms JsProof.JSCert.Source.ByteIndex.seven
#print axioms JsProof.JSCert.Source.ByteIndex.eight
#print axioms JsProof.JSCert.Source.ByteIndex.nine
#print axioms JsProof.JSCert.Source.ByteIndex.last_safe
#print axioms JsProof.JSCert.Source.ByteIndex.single_digit
#print axioms JsProof.JSCert.Source.ByteIndex.excluded
