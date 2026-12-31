import Test262IntlSubsecond
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.IntlSubsecond.Tests
open Objects.Intl.Subsecond
open Objects.Intl.Options (ascii)
open PromiseMethod (take)

def a : Stamp := ⟨1,58,99⟩
def b : Stamp := ⟨1,59,999⟩

example : Ready a := ready (by kernel_rfl)
example : Ready b := ready (by kernel_rfl)
example : Stamp.valid ⟨60,5,0⟩ = false := by kernel_rfl
example : Stamp.valid ⟨5,60,0⟩ = false := by kernel_rfl
example : Stamp.valid ⟨5,5,1000⟩ = false := by kernel_rfl
example : stringify a .omitted = ascii "01:58" := by kernel_rfl
example : stringify a .one = ascii "01:58.0" := by kernel_rfl
example : stringify a .two = ascii "01:58.09" := by kernel_rfl
example : stringify a .three = ascii "01:58.099" := by kernel_rfl
example : stringify b .two = ascii "01:59.99" := by kernel_rfl
example : splitAt b .two = pieces (ascii "01") (ascii "59") (some (ascii "99")) := by kernel_rfl
example : Rejected 0 ∧ Rejected 4 := invalid
example : Passed ⟨a,b,false,expected a b false (settings false)⟩ := verified (by kernel_rfl)
example : Passed ⟨a,b,true,expected a b true (settings true)⟩ := verified (by kernel_rfl)
example : verify ⟨a,b,false,expected b a false (settings false)⟩ = false := by kernel_rfl
example : verify ⟨a,b,true,expected a b true (settings false)⟩ = false := by kernel_rfl
example : verify ⟨a,b,true,[]⟩ = false := by kernel_rfl

def matchesWords (words : Words) (src : String) :=
  match lexAll src with
  | .ok ts => match take words ts with | some [] => true | _ => false
  | _ => false

example : matchesWords (create none)
    "new Intl.DateTimeFormat('en',{minute:'numeric',second:'numeric'});" = true := by kernel_rfl
example : matchesWords (create (some (.word "undefined")))
    "new Intl.DateTimeFormat('en',{minute:'numeric',second:'numeric'});" = false := by kernel_rfl
example : matchesWords (create (some (.number 2)))
    "new Intl.DateTimeFormat('en',{minute:'numeric',second:'numeric',fractionalSecondDigits:2});" =
    true := by kernel_rfl
example : matchesWords (pairTests 2 "second" (.word "second"))
    "assert.sameValue(parts[2].value,second,`second part value. ${message}`);assert.sameValue(parts[2].type,'second',`second part type. ${message}`);" = true := by kernel_rfl

#print axioms JsProof.Test262.IntlSubsecond.passBoth
#print axioms JsProof.Test262.IntlSubsecond.verified
#print axioms JsProof.Objects.Intl.Subsecond.pair
#print axioms JsProof.Objects.Intl.Subsecond.invalid
end JsProof.Test262.IntlSubsecond.Tests
