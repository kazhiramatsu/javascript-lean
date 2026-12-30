import Test262IntlSegmentOffset

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.IntlSegmentOffset.Tests
open Values Objects
open GeneratorMeta (V num str)

example : ∃ vs, Rows false vs := convertedZero
example : ∃ vs, Rows true vs := convertedOne
example : zeroFields [0xd800,0x301] := first (by decide)
example : oneFields [97,32,99] := second
example : Arg.negativeZero.value = some (.primitive (.number .negZero)) := by kernel_rfl
example : check false (.primitive (.number .nan)) = true := by kernel_rfl
example : check false (str "1") = false := by kernel_rfl
example : check true (str "-1.49") = false := by kernel_rfl
example : check true (str "14.9E-1") = true := by kernel_rfl
example : check true (.primitive (.big 1)) = false := by kernel_rfl
example : verify false ⟨false,[]⟩ = false := by kernel_rfl
example : verify true ⟨true,[97,33,99]⟩ = false := by kernel_rfl
example : verify false ⟨true,fixture⟩ = false := by kernel_rfl

def accepted (one : Bool) (xs : List Arg) (s : String) :=
  match lexAll s with
  | .ok t => (takeArgs one xs t).any List.isEmpty
  | _ => false

example : accepted true [.literal false "14.9E-1",.custom]
    "14.9E-1,{[Symbol.toPrimitive]() {return 1;}},];" = true := by kernel_rfl
example : accepted true [.custom]
    "{[Symbol.toPrimitive]() {return /*\n*/ 1;}},];" = false := by kernel_rfl
example : accepted false [.numberer]
    "{valueOf(){ return 0.1; }},];" = true := by kernel_rfl
example : accepted false [.numberer]
    "{valueOf(){ return 0.11; }},];" = false := by kernel_rfl
example : accepted true [.literal false "14.9e-1"] "14.9 e - 1,];" = false := by kernel_rfl

end JsProof.Test262.IntlSegmentOffset.Tests

#print axioms JsProof.Test262.IntlSegmentOffset.passBoth
#print axioms JsProof.Test262.IntlSegmentOffset.verified
