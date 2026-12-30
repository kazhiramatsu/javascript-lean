import Test262Reflexivity
import Test262IntlNumericAbrupt

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlNumericAbrupt.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.NumericAbrupt
example : verify .number = true := by kernel_rfl
example : verify .bigint = true := by kernel_rfl
example : verify .string = true := by kernel_rfl
example : Visits .bigint (schedule .bigint) base (.object 144) := visit (rejects .bigint) ready _
example : Request.error (.locale .null) = .type := rfl
example : Request.error (.locale .short) = .range := rfl
example : Request.error (.options .missing) = .type := rfl
example : Request.error (.options .money) = .range := rfl
example : Message.Serialized .significant := Message.serialized _
example : Message.Interpolated .nan := Message.interpolated _

def headOK (f : Family) (src : String) :=
  match lexAll src with
  | .ok ts => (PromiseMethod.take (Read.site f).invoke ts).isSome
  | _ => false

example : headOK .bigint "0n.toLocaleString([])" = true := by kernel_rfl
example : headOK .bigint "0 n.toLocaleString([])" = false := by kernel_rfl
example : headOK .number "(0).toLocaleString([])" = true := by kernel_rfl
example : headOK .number "0n.toLocaleString([])" = false := by kernel_rfl
example : headOK .string "''.localeCompare('a', [])" = false := by kernel_rfl
example : headOK .string "''.localeCompare('', [])" = true := by kernel_rfl

#print axioms JsProof.Objects.Intl.NumericAbrupt.passed
#print axioms JsProof.Test262.IntlNumericAbrupt.passBoth
end JsProof.Test262.IntlNumericAbrupt.Checks
