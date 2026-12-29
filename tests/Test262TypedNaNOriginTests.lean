import Test262Reflexivity
import Test262TypedNaNOrigin

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedNaNOrigin.Checks
open Objects Values

def accepted (text : String) :=
  match lexAll text with
  | .ok ts => (Read.body ts).isSome
  | .error _ => false

example : accepted "function(){return NaNs[i++];}" = true := by kernel_rfl
example : accepted "function(){return NaNs[++i];}" = false := by kernel_rfl
example : accepted "function(){return\nNaNs[i++];}" = false := by kernel_rfl
example : accepted "function(){return NaNs[i/*\n*/++];}" = false := by kernel_rfl
example : verify (.mapped 1) = false := by kernel_rfl
example : verify (.mapped 0) = true := by kernel_rfl

def distinguish : Choice := fun i => some (0x7fc00000+i)
def entry (i : Nat) :=
  TypedColumn.update (TypedNaNCopy.stock .float32) true i 0x7fc00000 true

example : pick distinguish (entry 0) ≠ pick distinguish (entry 1) := by decide
example : (entry 0).format.decode (pick distinguish (entry 0)) =
    .primitive (.number .nan) := by kernel_rfl
example : (entry 1).format.decode (pick distinguish (entry 1)) =
    .primitive (.number .nan) := by kernel_rfl

#print axioms JsProof.Test262.TypedNaNOrigin.passBoth
#print axioms JsProof.Test262.TypedNaNOrigin.Paired.allowed
#print axioms JsProof.Test262.TypedNaNOrigin.Paired.bytes
#print axioms JsProof.Test262.TypedNaNOrigin.mapped
end JsProof.Test262.TypedNaNOrigin.Checks
