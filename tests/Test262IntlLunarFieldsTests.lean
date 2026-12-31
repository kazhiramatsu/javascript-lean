import Test262IntlLunarFields

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Objects
namespace LunarFieldsExamples
open Intl.LunarFields
open Intl.Options (ascii)

def old : Input := ⟨.y19,⟨1899,12,1⟩⟩
def recent : Input := ⟨.y205,⟨2049,12,8⟩⟩
def bad : Input := ⟨.y205,⟨2049,11,8⟩⟩
def cohort : Program := ⟨.dangi,true,[.range recent old,.range old recent]⟩

example : Passed false cohort := verified (by kernel_rfl)
example : verify true cohort = false := by kernel_rfl
example : requests .chinese (.single recent) = false := by kernel_rfl
example : requests .dangi (.range recent bad) = false := by kernel_rfl
example : requests .dangi (.single bad) = false := by kernel_rfl
example : requests .chinese (.single ⟨.y21,⟨2099,11,21⟩⟩) = true := by kernel_rfl
example : requests .dangi (.range old old) = false := by kernel_rfl
example : spelling 3 (ascii "03") = true := by kernel_rfl
example : spelling 3 (ascii "003") = false := by kernel_rfl

def read (s : String) := match IntlLunarFields.lexAll s with
  | .ok ts => (IntlLunarFields.call true ts).isSome
  | _ => false
example : read "compareFormatRangeToPartsSnapshot(\"2050-01-01T00:00Z\",\"1900-01-01T00:00Z\", {relatedYear:1,month:2,day:3},{relatedYear:4,month:5,day:6});" = true := by kernel_rfl
example : read "compareFormatRangeToPartsSnapshot(\"2050-01-01T01:00Z\",\"1900-01-01T00:00Z\", {relatedYear:1,month:2,day:3},{relatedYear:4,month:5,day:6});" = false := by kernel_rfl

/-- The loop receiver and both parentheses are part of the source contract. -/
def loop (range : Bool) (s : String) : Bool := Id.run do
  let .ok ts := IntlLunarFields.lexAll s | return false
  let some [] := IntlDateFraction.take
    (IntlLunarFields.loopHead ++ IntlLunarFields.callback range) ts | return false
  return true

example : loop true
  "for(let [expectedType,expectedValue] of Object.entries(list)){const part=actualComponents.find(({type,source})" =
    true := by kernel_rfl
example : loop false
  "for(let [expectedType,expectedValue] of Object.entries(expectedComponents)){const part=actualComponents.find(({type})" =
    true := by kernel_rfl
example : loop true
  "for(let [expectedType,expectedValue] of list)){const part=actualComponents.find(({type,source})" =
    false := by kernel_rfl
example : loop false
  "for(let [expectedType,expectedValue] of Object.keys(expectedComponents)){const part=actualComponents.find(({type})" =
    false := by kernel_rfl
example : loop true
  "for(let [expectedType,expectedValue] of Object.entries(expectedComponents)){const part=actualComponents.find(({type,source})" =
    false := by kernel_rfl

end LunarFieldsExamples
#print axioms JsProof.Test262.IntlLunarFields.passBoth
#print axioms JsProof.Test262.IntlLunarFields.verified
#print axioms JsProof.Objects.Intl.LunarFields.verified
#print axioms JsProof.Objects.Intl.LunarFields.provider
#print axioms JsProof.Objects.Intl.LunarFields.examplesRun
