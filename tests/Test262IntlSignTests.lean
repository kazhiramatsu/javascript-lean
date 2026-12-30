import Test262Reflexivity
import Test262IntlSign

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSign.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Sign

example : Intl.Sign.format (profile .en) .dollars .auto (.finite true .hundredth) =
    ascii "($0.01)" := by kernel_rfl
example : Intl.Sign.format (profile .en) .dollars .negative (.finite true .tiny) =
    ascii "$0.00" := by kernel_rfl
example : Intl.Sign.format (profile .de) .dollars .exceptZero (.finite false .hundredth) =
    [43,48,44,48,49,160,36] := by kernel_rfl
example : Intl.Sign.format (profile .zh) .plain .always .nan =
    [43,38750,25976,20540] := by kernel_rfl
example : Intl.Sign.format (profile .ja) .plain .negative (.infinity true) =
    [45,8734] := by kernel_rfl
example : partition (profile .ko) .dollars .always (.finite true .zero) = [part "literal" [40],part "currency" [85,83,36],part "integer" [48],part "decimal" [46],part "fraction" [48,48],part "literal" [41]] := by kernel_rfl

def run (s : String) := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return verify p

def start := "const fmt = new Intl.NumberFormat('ko-KR',{maximumFractionDigits:1,signDisplay:'exceptZero'});"
def direct (a answer : String) : String :=
  start ++ "assert.sameValue(fmt.format(" ++ a ++ "),'0');" ++
  "assert.sameValue(fmt.format(-0.01),'" ++ answer ++ "');"

example : run (direct "0.01" "0") = true := by kernel_rfl
example : run (direct "0.01" "-0") = false := by kernel_rfl
example : run (direct "0 .01" "0") = false := by kernel_rfl
example : run (direct "0./*gap*/01" "0") = false := by kernel_rfl
example : run (direct "0.010" "0") = false := by kernel_rfl
example : run (direct "0.01" "0" ++ "throw 0;") = false := by kernel_rfl
example : verify ⟨.de,.negative,[]⟩ = false := by kernel_rfl
example : verify ⟨.de,.rounding,[[ascii "0"]]⟩ = false := by kernel_rfl
example : verify ⟨.ko,.currency,[[],[],[],[]]⟩ = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Sign.zeroes
#print axioms JsProof.Objects.Intl.Sign.nonzero_collapses
#print axioms JsProof.Test262.IntlSign.argument
#print axioms JsProof.Test262.IntlSign.passBoth
end JsProof.Test262.IntlSign.Checks
