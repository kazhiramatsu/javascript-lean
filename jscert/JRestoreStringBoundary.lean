import JNumbers

/-!
The canonical decimal key 2^31 is the exceptional magnitude in the
spec_to_int32 / abs test used in JsPrettyRules.v:5076–5087. Unlike a
negative spelling, it survives the round trip. These calculations use
the implementation in JNumbers. In JsNumber.v:33,73–75 several of the
corresponding numeric operations are parameters.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete

set_option exponentiation.threshold 4096

theorem underSignBit {k : Nat} (small : k < 2147483648) : signed32 k = k := by
  unfold signed32
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem signBitRoundTrip (k : Nat) :
    (signed32 k).natAbs = k ↔ k ≤ 2147483648 := by
  constructor
  · intro h
    have lo := Int.emod_nonneg ((k : Int) + 2147483648) (by decide : (4294967296 : Int) ≠ 0)
    have hi := Int.emod_lt_of_pos ((k : Int) + 2147483648) (by decide : (0:Int) < 4294967296)
    unfold signed32 at h
    omega
  · intro h
    by_cases e : k = 2147483648
    · subst k
      rfl
    · rw [underSignBit (by omega)]
      rfl

theorem onlyWrappedKey {k : Nat} (roundTrip : (signed32 k).natAbs = k)
    (negative : signed32 k < 0) :
    k = 2147483648 ∧ signed32 k = -2147483648 := by
  have hi := (signBitRoundTrip k).mp roundTrip
  by_cases small : k < 2147483648
  · rw [underSignBit small] at negative
    omega
  · have e : k = 2147483648 := by omega
    subst k
    exact ⟨rfl,rfl⟩

theorem splitDecimals : "2147483648".splitOn "e" = ["2147483648"] ∧
    "2147483648".splitOn "." = ["2147483648"] := by
  constructor
  all_goals
    rw [String.splitOn,ite_eq_right (by decide)]
    repeat'
      rw [String.splitOnAux]
      first
      | rw [ite_eq_left (by decide +kernel)]
        decide +kernel
      | rw [ite_eq_right (by decide +kernel),ite_eq_right (by decide +kernel)]

theorem magnitudeDigits : "2147483648".toNat? = some 2147483648 := by
  simp only [String.toNat?,String.Slice.toNat?,String.Slice.isNat,
    String.Slice.forIn_eq_forIn_toList,String.Slice.foldl_eq_foldl_toList,String.copy_toSlice]
  decide +kernel

theorem exponentZero : "0".toInt? = some 0 := by
  simp only [String.toInt?,String.Slice.toInt?,String.Slice.toNat?,String.Slice.isNat,
    String.Slice.forIn_eq_forIn_toList,String.Slice.foldl_eq_foldl_toList,String.copy_toSlice]
  decide +kernel

theorem decimalBig : decimalParts "2147483648" = some (.ofNat 2147483648) := by
  have neg : "2147483648".startsWith "-" = false := by decide +kernel
  have pos : "2147483648".startsWith "+" = false := by decide +kernel
  have exp : "0".startsWith "+" = false := by decide +kernel
  have lower : "2147483648".toLower = "2147483648" := by decide +kernel
  have head : ["2147483648"].headD "" = "2147483648" := rfl
  have rest (s : String) : ["2147483648"][1]?.getD s = s := rfl
  have app : "2147483648" ++ "" = "2147483648" := by decide +kernel
  unfold decimalParts
  simp only [neg,pos,exp,lower,Bool.false_or,Bool.false_eq_true,↓reduceIte,
    splitDecimals.1,splitDecimals.2,head,rest,app,exponentZero,magnitudeDigits]
  decide +kernel

def decimalUnits := [50,49,52,55,52,56,51,54,52,56]

theorem decimalValue : fromText decimalUnits = .ofNat 2147483648 := by
  have t : (String.ofList (decimalUnits.map Char.ofNat)).toLower.startsWith "0x" = false :=
    by decide +kernel
  have nz : decimalUnits.isEmpty = false := rfl
  have units : decimalUnits.any (· > 127) = false := rfl
  let ws := fun (n : Nat) =>
    [9,10,11,12,13,32,160,5760,6158,8232,8233,8239,8287,12288,65279].contains n ||
      (8192 ≤ n && n ≤ 8202)
  have trimmed : ((decimalUnits.dropWhile ws).reverse.dropWhile ws).reverse = decimalUnits :=
    by decide +kernel
  dsimp only [ws] at trimmed
  have num : decimalParts (String.ofList (decimalUnits.map Char.ofNat)) =
      some (.ofNat 2147483648) := by
    rw [show String.ofList (decimalUnits.map Char.ofNat) = "2147483648" from rfl,decimalBig]
  rw [fromText, ite_eq_right (by decide +kernel)]
  unfold fromTextUnchecked
  simp only [trimmed,t,nz,units,num,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rfl

theorem decimalToInt : signed32 (truncated (.ofNat 2147483648)) = -2147483648 := by rfl

theorem decimalText : numberString (.ofNat 2147483648) = "2147483648" := by decide +kernel

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.underSignBit
#print axioms JsProof.JSCert.Restore.signBitRoundTrip
#print axioms JsProof.JSCert.Restore.onlyWrappedKey
#print axioms JsProof.JSCert.Restore.splitDecimals
#print axioms JsProof.JSCert.Restore.magnitudeDigits
#print axioms JsProof.JSCert.Restore.exponentZero
#print axioms JsProof.JSCert.Restore.decimalBig
#print axioms JsProof.JSCert.Restore.decimalValue
#print axioms JsProof.JSCert.Restore.decimalToInt
#print axioms JsProof.JSCert.Restore.decimalText
