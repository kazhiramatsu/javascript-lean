import Test262TypedImmutableDescriptor
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedImmutableDescriptor.Examples
open Values Objects

def first : Cell := ⟨[49,51],[49,51],⟨false,true,false⟩⟩
def second : Cell := ⟨[55],[55],⟨false,true,false⟩⟩
example : verify ⟨first,second⟩ = true := by kernel_rfl
example : verify ⟨{first with flags := ⟨false,true,true⟩},second⟩ = false := by kernel_rfl
example : verify ⟨{first with expected := [49,52]},second⟩ = false := by kernel_rfl
example : verify ⟨{first with raw := [49,50,56]},second⟩ = false := by kernel_rfl
example : (do
    let .ok t := lexAll "verifyProperty(sample, '1', {value:value0,configurable:false,enumerable:true,writable:false});"
      | none
    Read.verify "value1" [49] t) = none := by kernel_rfl
#print axioms JsProof.Test262.TypedImmutableDescriptor.passBoth
#print axioms JsProof.Test262.TypedImmutableDescriptor.probe
end JsProof.Test262.TypedImmutableDescriptor.Examples
