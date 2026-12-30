import Test262Reflexivity
import Test262IntlInvalidOptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlInvalidOptions.Checks
open Objects Values




open GeneratorMeta (ascii str num)
open Intl.Constraint (Column)

def checked (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

def checkFraction (x : String) :=
  checked ("const invalidOptions=[" ++ x ++
    "];for(const fractionalSecondDigits of invalidOptions){" ++
    "assert.throws(RangeError,function(){new Intl.DateTimeFormat('en',{fractionalSecondDigits});}," ++
    "`test ${fractionalSecondDigits}`);}")

example : checkFraction "3.000001,-0.00001" = true := by kernel_rfl
example : checkFraction "'abc',4,'4','-1'" = true := by kernel_rfl
example : checkFraction "4,3.0" = false := by kernel_rfl
example : checkFraction "3 .000001" = false := by kernel_rfl
example : checkFraction "3.000001e-1" = false := by kernel_rfl
example : checkFraction "'invalid',2.999999" = false := by kernel_rfl

example : verify ⟨.numbers,false,true,[str "a-b",str "abc-de",str "abc-",str "1234-!"]⟩ = true :=
  by kernel_rfl
example : verify ⟨.numbers,false,true,[str "XX",str "Abc-000"]⟩ = false := by kernel_rfl
example : verify ⟨.dateDigits,false,true,[str "4",str "2"]⟩ = false := by kernel_rfl
example : verify ⟨.durationDigits,false,true,[num 9]⟩ = false := by kernel_rfl
example : verify ⟨.durationDigits,false,true,[num 10]⟩ = true := by kernel_rfl
example : verify ⟨.zoneName,false,false,[str "shortOffset"]⟩ = false := by kernel_rfl
example : verify ⟨.trailing,true,false,[str "auto "]⟩ = true := by kernel_rfl
example : checked "assert.throws(RangeError,function(){new Intl.NumberFormat([],{trailingZeroDisplay:'A'});});" = true :=
  by kernel_rfl

example : checked ("assert.sameValue(typeof Intl.RelativeTimeFormat,'function');" ++
    "const invalidOptions=['!'];for(const numberingSystem of invalidOptions){" ++
    "assert.throws(RangeError,function(){new Intl.RelativeTimeFormat('en',{numberingSystem});}," ++
    "`test ${numberingSystem}`);}") = true := by kernel_rfl

#print axioms JsProof.Test262.IntlInvalidOptions.passBoth
end JsProof.Test262.IntlInvalidOptions.Checks
