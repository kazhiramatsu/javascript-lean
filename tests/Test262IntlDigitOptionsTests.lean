import Test262Reflexivity
import Test262IntlDigitOptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDigitOptions.Checks
open Objects Values




open Intl.Digits (check)
open Intl.Options (ascii)

def accepted (s : String) : Bool :=
  match lexAll s with
  | .ok tokens => match parse tokens with
    | some p => verify p
    | none => false
  | _ => false

def mismatch (kind source : String) :=
  "assert.throws(" ++ kind ++ ",()=>{new Intl.NumberFormat([],{" ++ source ++ "});});"
example : accepted (mismatch "RangeError" "roundingIncrement: 5000.1") = true := by kernel_rfl
example : accepted (mismatch "TypeError" "roundingIncrement: 5,maximumSignificantDigits: 4") =
    true := by kernel_rfl
example : accepted (mismatch "RangeError" "roundingIncrement: 5,maximumSignificantDigits: 4") =
    false := by kernel_rfl
example : accepted (mismatch "RangeError" "roundingIncrement: 25,maximumFractionDigits:3") =
    true := by kernel_rfl
example : accepted (mismatch "RangeError" "roundingIncrement: 10,roundingIncrement: 7") =
    false := by kernel_rfl
example : accepted (mismatch "RangeError" "roundingIncrement: 2.5") = false := by kernel_rfl
example : accepted (mismatch "RangeError" "unknown: 3") = false := by kernel_rfl
example : accepted (mismatch "RangeError" "maximumFractionDigits: -1,minimumSignificantDigits: 3")
    = false := by kernel_rfl

def edge (line : String) :=
  "let wontThrow=new Intl.NumberFormat(undefined,{maximumFractionDigits:5});assert.throws(RangeError,()=>{return" ++ line ++ "new Intl.NumberFormat(undefined,{maximumFractionDigits:300});});"
example : accepted (edge " ") = true := by kernel_rfl
example : accepted (edge "\n") = false := by kernel_rfl

example : verify [.amount (ascii "ZZZ") (.ofNat 1) 1] = true := by kernel_rfl
example : verify [.amount (ascii "ZZZ") (.ofNat 1) 2] = false := by kernel_rfl
example : verify [.amount (ascii "ZZ") (.ofNat 1) 1] = false := by kernel_rfl

#print axioms JsProof.Test262.IntlDigitOptions.passBoth
end JsProof.Test262.IntlDigitOptions.Checks
