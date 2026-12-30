import Test262Reflexivity
import Test262IntlProbeRecord

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlProbeRecord.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Info
def weekdayNames := [ascii "firstDay",ascii "weekend"]
def pluralNames := ["zero","one","two","few","many","other"].map ascii
def displayNames := ["locale","style","type","fallback","languageDisplay"].map ascii

example : verify false (.week weekdayNames) = true := by kernel_rfl
example : verify false (.week weekdayNames.reverse) = false := by kernel_rfl
example : verify false (.plural pluralNames) = true := by kernel_rfl
example : verify false (.plural (pluralNames.drop 1)) = false := by kernel_rfl
example : verify false (.display displayNames (ascii "en-US") displayNames) = false := by kernel_rfl
example : verify true (.display displayNames (ascii "en-US") displayNames) = true := by kernel_rfl
example : verify true (.direction [ascii "direction"]) = true := by kernel_rfl
example : verify false (.direction [ascii "direction"]) = false := by kernel_rfl
example : verify true (.direction []) = false := by kernel_rfl

def checks (s : String) :=
  match lexAll s with
  | .ok ts => match parse ts with
    | some program => verify true program
    | none => false
  | _ => false

def directionTest (flag : String) :=
  "const result=new Intl.Locale('en').getTextInfo();assert.compareArray(Reflect.ownKeys(result),['direction']);" ++
  "verifyProperty(result,'direction',{writable:true,enumerable:true,configurable:" ++ flag ++ "});" ++
  "const direction=new Intl.Locale('en').getTextInfo().direction;assert(direction==='rtl'||direction==='ltr','ltr or rtl');"

example : checks (directionTest "true") = true := by kernel_rfl
example : checks (directionTest "false") = false := by kernel_rfl
example : checks (directionTest "true" ++ "void 3;") = false := by kernel_rfl

def spread : Week := ⟨.sun,[.tue,.fri],by decide⟩
example : Table27 spread :=
  ⟨(fun h => nomatch h), .cons (by
    intro d mem
    cases List.mem_singleton.mp mem
    exact (by decide : 2 ≤ 5)) (.cons (fun _ h => nomatch h) .nil)⟩

#print axioms JsProof.Objects.Intl.Info.sorted_days
#print axioms JsProof.Test262.IntlProbeRecord.unknown_direction
#print axioms JsProof.Test262.IntlProbeRecord.passBoth
end JsProof.Test262.IntlProbeRecord.Checks
