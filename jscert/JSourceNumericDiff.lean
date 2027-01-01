import JSourceNumericGuard
import JSourceReplayKey

/-! Two exact counterexamples to the previous spelling parser, plus
unchanged signed exponents and explicit edition boundaries. All inputs
below are *string* operands. A source-number lexer has different rules. -/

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

private theorem previousDecimal {k : Text} (s : String)
    (trim : (((k.dropWhile ByteIndex.spaces).reverse.dropWhile ByteIndex.spaces).reverse = k))
    (full : k.isEmpty = false) (ascii : k.any (· > 127) = false)
    (encoded : String.ofList (k.map Char.ofNat) = s)
    (dec : s.toLower.startsWith "0x" = false) :
    fromTextUnchecked k = (decimalParts s).getD .nan := by
  unfold fromTextUnchecked
  unfold ByteIndex.spaces at trim
  simp only [trim,full,ascii,encoded,dec,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rfl

local macro "separateDecimal" : tactic => `(tactic| (
  rw [String.splitOn,ite_eq_right (by decide)]
  repeat'
    rw [String.splitOnAux]
    first
    | rw [ite_eq_left (by decide +kernel)]
      decide +kernel
    | rw [ite_eq_right (by decide +kernel),ite_eq_right (by decide +kernel)]
    | rw [ite_eq_right (by decide +kernel),ite_eq_left (by decide +kernel)]
      dsimp only
      rw [ite_eq_left (by decide +kernel)]))

local macro "unchecked " lit:str " whole " body:str " chunks " pieces:term
    " exp " exp:str " signed " signed:str : tactic => `(tactic| (
  rw [previousDecimal $lit (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  have neg : ($lit : String).startsWith "-" = false := by decide +kernel
  have pos : ($lit : String).startsWith "+" = false := by decide +kernel
  have lower : ($lit : String).toLower = $lit := by decide +kernel
  have split : ($lit : String).splitOn "e" = $pieces := by separateDecimal
  have dot : ($body : String).splitOn "." = [$body] := by separateDecimal
  have exp : ($pieces : List String)[1]?.getD "0" = $exp := rfl
  have sign : (if ($exp : String).startsWith "+"
      then (($exp : String).drop 1).toString else $exp) = $signed := by decide +kernel
  have head : ($pieces : List String).headD "" = $body := rfl
  have h : [$body].headD "" = $body := rfl
  have rem : [$body][1]?.getD "" = "" := rfl
  have append : ($body : String) ++ "" = $body := by decide +kernel
  unfold decimalParts
  simp only [neg,pos,Bool.false_or,Bool.false_eq_true,↓reduceIte,lower,split,dot,exp,sign,head,
    h,rem,append,String.toNat?,String.toInt?,String.Slice.toInt?,String.Slice.toNat?,
    String.Slice.isNat,String.Slice.forIn_eq_forIn_toList,String.Slice.foldl_eq_foldl_toList,
    String.copy_toSlice]
  decide +kernel))

theorem NumberInput.old_separator :
    fromTextUnchecked (StringReplay.unitsOf "1_2") = .ofNat 12 := by
  unchecked "1_2" whole "1_2" chunks ["1_2"] exp "0" signed "0"

theorem NumberInput.old_signs :
    fromTextUnchecked (StringReplay.unitsOf "10e+-1") = .ofNat 1 := by
  unchecked "10e+-1" whole "10" chunks ["10","+-1"] exp "+-1" signed "-1"

theorem NumberInput.repaired (s : Text)
    (exampleText : s = StringReplay.unitsOf "1_2" ∨ s = StringReplay.unitsOf "10e+-1") :
    Test262.NumericText.toNumber s = some .nan ∧ fromText s = .nan ∧
    fromTextUnchecked s ≠ fromText s ∧ StringReplay.signed s = 0 := by
  rcases exampleText with rfl | rfl
  · rw [NumberInput.old_separator]
    decide +kernel
  · rw [NumberInput.old_signs]
    decide +kernel

theorem NumberInput.ordinary_exponent :
    fromText (StringReplay.unitsOf "10e-1") = .ofNat 1 ∧
    fromText (StringReplay.unitsOf "10e+1") = .ofNat 100 ∧
    Test262.NumericText.toNumber (StringReplay.unitsOf "10e-1") = some (.ofNat 1) ∧
    Test262.NumericText.toNumber (StringReplay.unitsOf "10e+1") = some (.ofNat 100) := by
  refine ⟨?_,?_,by decide +kernel,by decide +kernel⟩
  · rw [NumberInput.preserved (by decide +kernel) (by decide +kernel)]
    unchecked "10e-1" whole "10" chunks ["10","-1"] exp "-1" signed "-1"
  · rw [NumberInput.preserved (by decide +kernel) (by decide +kernel)]
    unchecked "10e+1" whole "10" chunks ["10","+1"] exp "+1" signed "1"

/-- ES5 has no binary/octal string prefix. This observation is independent
of the underscore repair. The port also trims U+180E, which the modern
StringNumericLiteral grammar no longer treats as space. -/
theorem NumberInput.editions :
    fromText (StringReplay.unitsOf "0b10") = .nan ∧
    Test262.NumericText.toNumber (StringReplay.unitsOf "0b10") = some (.ofNat 2) ∧
    fromText (StringReplay.unitsOf "0o10") = .nan ∧
    Test262.NumericText.toNumber (StringReplay.unitsOf "0o10") = some (.ofNat 8) ∧
    fromText [0x180e] = .posZero ∧ Test262.NumericText.toNumber [0x180e] = some .nan := by
  refine ⟨?_,by decide +kernel,?_,by decide +kernel,by decide +kernel,?_⟩
  · rw [NumberInput.preserved (by decide +kernel) (by decide +kernel)]
    unchecked "0b10" whole "0b10" chunks ["0b10"] exp "0" signed "0"
  · rw [NumberInput.preserved (by decide +kernel) (by decide +kernel)]
    unchecked "0o10" whole "0o10" chunks ["0o10"] exp "0" signed "0"
  · exact Test262.NumericText.Invalid.number Test262.NumericText.Invalid.mongolian
      (by decide) (by decide)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.old_separator
#print axioms JsProof.JSCert.Source.NumberInput.old_signs
#print axioms JsProof.JSCert.Source.NumberInput.repaired
#print axioms JsProof.JSCert.Source.NumberInput.ordinary_exponent
#print axioms JsProof.JSCert.Source.NumberInput.editions
