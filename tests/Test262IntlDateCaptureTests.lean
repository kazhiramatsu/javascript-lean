import Test262IntlDateCapture

set_option backward.match.sparseCases false
set_option Elab.async false
open JsProof.Test262 JsProof.Objects
namespace DateCaptureExamples
open IntlDateCapture Intl.DateCapture
open Intl.Options (ascii field)

example : Matrix (ascii "2024-02-29T01:02:03Z") := matrix (by kernel_rfl)
example : accepted (ascii "2024-02-30T01:02:03Z") = false := by kernel_rfl

def day : Dates.Parts := ⟨2013,1,3,0,0,0,0⟩
example : Exotic day english english english english := exotic (by kernel_rfl)
example : criterion day english english english {english with day:=ascii "2-digit"} = false :=
  by kernel_rfl
example : criterion day english {english with month:=ascii "numeric"} english english = false :=
  by kernel_rfl
example : (data english .inherited).node 1 = some {prototype:=some 2} := rfl
example : (table false english).own (field "day") =
    some (.data (string (ascii "numeric")) false false false) := rfl
example (q : Request) (call : Calls Unit) :
    Get call (data q .hidden) 1 (field "month") (.object 1) 3
      (.normal (string q.month),data q .hidden) := received call q .hidden (field "month")

def options (s : String) :=
  match lexAll s with
  | .ok ts => (monthDay true ts).isSome
  | _ => false

example : options "{month:{value:'short',enumerable:false},day:{value:'numeric',enumerable:false},}" =
    true := by kernel_rfl
example : options "{month:{value:'short',enumerable:true},day:{value:'numeric',enumerable:false},}" =
    false := by kernel_rfl

end DateCaptureExamples

#print axioms JsProof.Test262.IntlDateCapture.passBoth
#print axioms JsProof.Test262.IntlDateCapture.verified
#print axioms JsProof.Objects.Intl.DateCapture.same3
#print axioms JsProof.Objects.Intl.DateCapture.matrix
#print axioms JsProof.Objects.Intl.DateCapture.exotic
