import Test262Reflexivity
import Test262TypedSetRetry

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSetRetry.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def source := "assert.sameValue(typeof TypedArray.prototype.set,\"function\",\"implements TypedArray.prototype.set\");\nassert.sameValue(typeof ArrayBuffer.prototype.resize,\"function\",\"implements ArrayBuffer.prototype.resize\");\ntestWithTypedArrayConstructors(TA=>{\nvar BPE=TA.BYTES_PER_ELEMENT;\nvar ab=new ArrayBuffer(BPE*2,{maxByteLength:BPE*5});\nvar target=new TA(ab,0,2);\nvar source=new TA(new ArrayBuffer(BPE*2));\nvar expectedError;\ntry{ab.resize(BPE*1);expectedError=TypeError;}catch(_){expectedError=Test262Error;}\nassert.throws(expectedError,()=>{target.set(source,0);throw new Test262Error(\"The `set` operation completed successfully.\");});\n},null,[\"passthrough\"]);"
example : accepts source = true := by kernel_rfl

example : verify ⟨.big,2,2,0⟩ = true := by kernel_rfl
example : verify ⟨.big,2,5,2⟩ = false := by kernel_rfl
example : verify ⟨.numeric,3,2,1⟩ = false := by kernel_rfl
example : verify ⟨.numeric,2,4,3⟩ = false := by kernel_rfl
example : expected true ≠ expected false := by decide
example : Row ⟨.numeric,2,2,1⟩ .uint32 := row (by kernel_rfl) _

#print axioms JsProof.Test262.TypedSetRetry.passBoth
#print axioms JsProof.Test262.TypedSetRetry.failed
#print axioms JsProof.Test262.TypedSetRetry.returned
end JsProof.Test262.TypedSetRetry.Checks
