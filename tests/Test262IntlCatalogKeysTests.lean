import Test262Reflexivity
import Test262IntlCatalogKeys

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCatalogKeys.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Catalogue.Keys

def audit (s : String) :=
  match lexAll s with
  | .ok ts => match parse ts with
    | some p => verify false p
    | _ => false
  | _ => false
def loop (s : String) :=
  "const invalidKeys=[" ++ s ++ ",];for(let key of invalidKeys){" ++
  "assert.throws(RangeError,function(){Intl.supportedValuesOf(key);},'key: '+key);}"

example : audit (loop "'calendar\\0','timeZones',Math.PI,[],{},123n") = true := by kernel_rfl
example : audit (loop "'currency'") = false := by kernel_rfl
example : audit (loop "'Calendar', 'calendar'") = false := by kernel_rfl
example : audit (loop "'calendar\\00'") = false := by kernel_rfl
example : audit (loop "Object()") = false := by kernel_rfl
example : audit (loop "[] , []") = false := by kernel_rfl
example : audit (loop "NaN,0,true,false,null,undefined") = true := by kernel_rfl
example : audit (loop "123 n") = false := by kernel_rfl
example : audit (loop "Math.PI" ++ "1;") = false := by kernel_rfl
example : verify true .coerce = true := rfl
example : verify false .coerce = false := rfl

example (xs) (h : xs.length ≤ Arrays.maxLength) :
    asText (last xs) (.symbol 2) (.typeError,last xs) := (traced xs h).symbol
example : ∃ t, Run root [.atom .array,.atom .pi,.atom .record] t := run rfl []
example : Intl.Catalogue.parseKind (ascii "numberingSystem") = some .numerals := by kernel_rfl

#print axioms JsProof.Test262.IntlCatalogKeys.passBoth
end JsProof.Test262.IntlCatalogKeys.Checks
