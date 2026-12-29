import Test262Reflexivity
import Test262TypedCtorBacked

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBacked.Checks
open Objects Values




def intCase : TypedCtorBacked.Program := ⟨false,12,.ordinary⟩
def bigCase : TypedCtorBacked.Program := ⟨true,16,.ordinary⟩

example : verify intCase = true := by kernel_rfl
example : verify bigCase = true := by kernel_rfl
example : Passed intCase := verified rfl
example : Passed bigCase := verified rfl
example : verify {intCase with bytes:=6} = false := by kernel_rfl
example : verify {bigCase with expected:=.shared} = false := by kernel_rfl
example : verify {bigCase with bytes:=4} = false := by kernel_rfl

def enter (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (Read.enter false "Ctor" "view" "input" ts).isSome
  | .error _ => false

example : enter "testWithTypedArrayConstructors(function(Ctor,makeCtorArg){var view=new Ctor(input);" = true :=
  by kernel_rfl
example : enter "testWithTypedArrayConstructors(function(Ctor,makeCtorArg){var view=new Ctor(other);" = false :=
  by kernel_rfl

#print axioms JsProof.Test262.TypedCtorBacked.passBoth
#print axioms JsProof.Test262.TypedCtorBacked.Buffer.distinct
#print axioms JsProof.Test262.TypedCtorBacked.View.copied
#print axioms JsProof.Test262.TypedCtorBacked.Buffer.no_species
end JsProof.Test262.TypedCtorBacked.Checks
