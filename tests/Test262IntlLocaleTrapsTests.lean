import Test262Reflexivity
import Test262IntlLocaleTraps

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlLocaleTraps.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.LocaleTraps
open Assign (lengthKey indexKey)

example : verify .has = true := by kernel_rfl
example : verify .read = true := by kernel_rfl
example : (output .read).length = 5 := rfl
example : (output .has).length = 8 := rfl
example : found (keyValue (indexKey 6)) = false := by kernel_rfl
example : found (keyValue lengthKey) = true := by kernel_rfl
example : sameIndex (ascii "length") = false := by kernel_rfl

def inequality (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  return (PromiseMethod.take [.word "!=",.minus,.number 1] ts).isSome

example : inequality "! = -1" = false := by kernel_rfl
example : inequality "!== -1" = false := by kernel_rfl
example : inequality "!= -1" = true := by kernel_rfl

def returned (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some t := PromiseMethod.take [.word "return"] ts | return false
  return PromiseMethod.sameLine t &&
    (PromiseMethod.take [.word "Reflect",.dot,.word "has",.lp,.word "...",.word "arguments",.rp] t).isSome

example : returned "return Reflect.has(...arguments)" = true := by kernel_rfl
example : returned "return\nReflect.has(...arguments)" = false := by kernel_rfl
example : returned "return /*\n*/ Reflect.has(...arguments)" = false := by kernel_rfl
example : returned "return Reflect.has(. . .arguments)" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.LocaleTraps.pushReads
#print axioms JsProof.Objects.Intl.LocaleTraps.pushHas
#print axioms JsProof.Objects.Intl.LocaleTraps.executes
#print axioms JsProof.Test262.IntlLocaleTraps.passBoth
end JsProof.Test262.IntlLocaleTraps.Checks
