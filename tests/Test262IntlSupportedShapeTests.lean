import Test262Reflexivity
import Test262IntlSupportedShape

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSupportedShape.Checks
open Objects Values




open Intl.Options (ascii)

example : verify false (.properties .list) = true := rfl
example : verify true (.properties .list) = false := rfl
example : verify false (.properties .locale) = false := rfl
example : legal [ascii "de",ascii "de"] = false := by kernel_rfl
example : legal [ascii "0-bad"] = false := by kernel_rfl

example : Intl.SupportedAll.erased.node Intl.SupportedAll.id =
    some ((Intl.SupportedAll.obj Intl.SupportedAll.tag).erase Intl.SupportedAll.slot) := rfl
example : (Intl.SupportedAll.erased.node Intl.SupportedAll.id).bind Arrays.lengthOf =
    some (1,true) := rfl
example : (Intl.SupportedAll.erased.node Intl.SupportedAll.id).bind
    (fun o => o.own (Assign.indexKey 0)) = none := rfl

def probes (name : String) :=
  "assert.sameValue(typeof Intl.ListFormat.supportedLocalesOf,'function');assert.compareArray(Intl.ListFormat.supportedLocalesOf('it'),['it']); const multiLocale=['en-GB','es'];assert.compareArray(Intl." ++ name ++ ".supportedLocalesOf(multiLocale,{ localeMatcher : 'lookup' }),multiLocale);"

def accepted (name : String) : Bool :=
  match lexAll (probes name) with
  | .ok ts => match parse ts with
    | some p => verify true p
    | none => false
  | _ => false

example : accepted "ListFormat" = true := by kernel_rfl
example : accepted "Segmenter" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlSupportedShape.passBoth
end JsProof.Test262.IntlSupportedShape.Checks
