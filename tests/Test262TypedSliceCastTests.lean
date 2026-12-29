import Test262Reflexivity
import Test262TypedSliceCast

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSliceCast.Checks
open Objects Values

def n (x : Nat) : Datum := .number (.ofNat x)

example : verify ⟨.numeric,[n 3,n 81]⟩ = true := by kernel_rfl
example : verify ⟨.big,[.big 7,.big 81]⟩ = true := by kernel_rfl
example : verify ⟨.numeric,[]⟩ = false := by kernel_rfl
example : verify ⟨.numeric,[n 128]⟩ = false := by kernel_rfl
example : verify ⟨.big,[.big (-1)]⟩ = false := by kernel_rfl
example : other .numeric .int8 = .uint8 := by kernel_rfl
example : other .numeric .float64 = .int8 := by kernel_rfl
example : other .big .bigInt64 = .bigUint64 := by kernel_rfl

def checkBranch (s : String) :=
  match lexAll s with
  | .ok t => (Read.choose .numeric t).isSome
  | _ => false

example : checkBranch "new TA(makeCtorArg(arr));var other=TA===Int8Array?Uint8Array:Int8Array;" =
    true := by kernel_rfl
example : checkBranch "new TA(makeCtorArg(arr));var other=TA==Int8Array?Uint8Array:Int8Array;" =
    false := by kernel_rfl
example : checkBranch "new TA(makeCtorArg(arr));var other=TA===Int8Array?Int8Array:Uint8Array;" =
    false := by kernel_rfl

#print axioms JsProof.Test262.TypedSliceCast.passBoth
#print axioms JsProof.Test262.TypedSliceCast.converted
#print axioms JsProof.Test262.TypedSliceCast.invoked
end JsProof.Test262.TypedSliceCast.Checks
